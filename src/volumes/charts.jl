using Random
using Statistics

# Each of the four gaps is the largest in a subtree of consecutive gaps.
# The list of pairs is (gap, parent); parent 0 marks the largest gap.
function gap_trees(lo=1, hi=4, parent=0)
    res = Vector{Tuple{Int,Int}}[]
    lo>hi && return [Tuple{Int,Int}[]]
    for i in lo:hi, a in gap_trees(lo,i-1,i), b in gap_trees(i+1,hi,i)
        push!(res,[(i,parent); a; b])
    end
    res
end

function gap_logs(tree,s,scale)
    logs = (0.,0.,0.,0.)
    @inbounds for k in 1:3
        i,j = tree[k+1]
        logs = Base.setindex(logs,logs[j]-scale*(1/s[k]^2-1),i)
    end
    logs
end

# r=s². At s=0 one neck is pinched. The WP measure there factors into
# the measures for the two components and the limiting normal density.
function wp_sample(tree,rs,scale,h,density=wp_density)
    parts = zeros(Int,4)
    logs = zeros(4)
    parts[first(tree)[1]]=1
    np = 1
    jac = 1.
    for k=1:3
        i,j = tree[k+1]
        r = rs[k]
        if iszero(r)
            np += 1
            parts[i] = np
            jac *= 2*pi^1.5/sqrt(scale)
        else
            parts[i] = parts[j]
            logs[i] = logs[j]-scale*(1/r-1)
            jac *= 2scale/(r*sqrt(r))
        end
    end
    for p=1:np
        l = logs[parts.==p]
        length(l)==1 && continue
        jac *= density(l;h)
    end
    jac
end

# Integrate the same piecewise polynomial used for point evaluation.
# Gauss-Legendre on each subinterval is exact for these polynomials in s.
function wp_weights(nodes)
    n = length(nodes)
    rule = eigen(SymTridiagonal(zeros(n),[k/sqrt(4k^2-1) for k=1:n-1]))
    w = zeros(n)
    basis = similar(w)
    cut = sqrt(nodes[2])
    for (lo,hi) in ((0.,cut),(cut,1.)), (j,t) in enumerate(rule.values)
        s = lo+(hi-lo)*(1+t)/2
        lagrange!(basis,nodes,s*s)
        w .+= ((hi-lo)*rule.vectors[1,j]^2).*basis
    end
    w
end

function wp_grid(trees,m,scale,h; neck=42.)
    # Sample the boundary value exactly. Keep the positive nodes away
    # from extremely long cylinders, where even a small skew in G can
    # mean a large relative error in its smallest eigenvalue.
    lo = scale/(neck+scale)
    nodes = [0.; [lo+(1-lo)*sinpi(k/(2(m-1)))^2 for k in 0:m-1]]
    w = wp_weights(nodes)
    wp_quadrature(trees,nodes,w,scale,h)
end

# Both quadratures use r=s² nodes with weights for integration in s.
function wp_quadrature(trees,nodes,w,scale,h,density=wp_density)
    m = length(nodes)-1
    table = [zeros(m+1,m+1,m+1) for t in trees]
    jobs = [(t,I) for t in eachindex(trees) if trees[t][1][1]<=2 for I in CartesianIndices(table[1])]
    Threads.@threads for k in eachindex(jobs)
        t,I = jobs[k]
        rs = ntuple(j->nodes[I[j]],3)
        table[t][I] = wp_sample(trees[t],rs,scale,h,density)
    end
    for (t,tree) in enumerate(trees)
        first(tree)[1]<=2 && continue
        rev = [(5-i,j==0 ? 0 : 5-j) for (i,j) in tree]
        b = findfirst(v->all(in(v),rev),trees)
        perm = [findfirst(==(k),trees[b])-1 for k in rev[2:end]]
        table[t] = permutedims(table[b],perm)
    end
    volume = sum(A[i,j,k]*w[i]*w[j]*w[k] for A in table, i in 1:m+1, j in 1:m+1, k in 1:m+1)
    # Integrate all nine boundary divisors, grouped by the block of
    # marks which collide. Each is a product of two smaller chambers.
    faces = Dict{Tuple{Int,Int},Float64}()
    for (tree,A) in zip(trees,table), k in 1:3
        sub = [tree[k+1][1]]
        for (i,p) in tree
            p in sub && push!(sub,i)
        end
        key = (minimum(sub),maximum(sub)+1)
        slice = selectdim(A,k,1)
        faces[key] = get(faces,key,0.)+dot(w,slice*w)*sqrt(scale)/(2pi^1.5)
    end
    (;table,nodes,volume,faces)
end

function lagrange!(w,nodes,r)
    n = length(nodes)
    fill!(w,0.)
    if r<nodes[2]
        # The collar uses its limiting density and the nearest three
        # samples. Extrapolating the high-order polynomial is unstable.
        @inbounds for j in 1:4
            w[j]=1.
            for k in 1:4
                k==j && continue
                w[j] *= (r-nodes[k])/(nodes[j]-nodes[k])
            end
        end
        return w
    end
    tot = 0.
    @inbounds for j in 2:n
        if nodes[j]==r
            fill!(w,0.)
            w[j]=1.
            return w
        end
        w[j] = (isodd(j) ? 1. : -1.) * (j==2 || j==n ? .5 : 1.) / (r-nodes[j])
        tot += w[j]
    end
    w ./= tot
end

function interpolate_wp(A,nodes,s,w)
    a,b,c = w
    for j in 1:3
        lagrange!(w[j],nodes,s[j]^2)
    end
    v = 0.
    @inbounds for k in axes(A,3)
        z = 0.
        for j in axes(A,2)
            y = 0.
            @simd for i in axes(A,1)
                y += A[i,j,k]*a[i]
            end
            z += y*b[j]
        end
        v += z*c[k]
    end
    v>0 || error("non-positive WP interpolation at $s, increase --grid")
    v
end
