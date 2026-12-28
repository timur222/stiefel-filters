# Integrate the WP interpolant on the actual triangles, without a genus test.
# Intended to be included inside the GenusOne module.
include("wp.jl")
include("charts.jl")

# Recover the ordered gap tree. Its three coordinates are log-ratios.
function wp_at(logs,trees,grid,work)
    @inbounds for (k,tree) in enumerate(trees)
        d = ntuple(3) do j
            i,p = tree[j+1]
            logs[p]-logs[i]
        end
        minimum(d)<0 && continue
        s = ntuple(j->sqrt(4/(4+d[j])),3)
        return interpolate_wp(grid.table[k],grid.nodes,s,work) * (prod(s)/8)^3
    end
    error("unresolved gap order at $logs")
end

# Maps the two panels of (0,d) to a unit interval, returning log(x)
# and the absolute quadrature weight in log(x). The panel change is at 1.
function log_rule(rule,ld)
    points = Tuple{Float64,Float64}[]
    for (r,w) in rule
        push!(points,(min(0.,ld)-4*(1/r^2-1),8w/r^3))
        if ld>0
            e = -expm1(-ld/2)
            v = 1-e*(1-r)
            push!(points,(-2log(v),2w*e/v))
        end
    end
    points
end
logadd(a,b) = max(a,b)+log1p(exp(-abs(a-b)))
logexpgap(x) = x < -36 ? x : log(-expm1(-exp(x)))

# In a+b+c=t, use a=log(B/A), b=log(C/B), c=log(D/C).
# A triangle has base (p,0,q) and residual width d. Order its three
# residuals in all six ways and write them as (d,X,Y)/(1+X/d+Y/d).
const PERMS = ((1,2,3),(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1))

function wp_triangle(lt,wt,lp,lq,ld,rule,trees,grid,work)
    value = 0.
    for (lx,wx) in log_rule(rule,ld), (ly,wy) in log_rule(rule,lx)
        lden = log1p(exp(lx-ld)+exp(ly-ld))
        l = (ld-lden,lx-lden,ly-lden)
        jac = (lt-lden)+l[2]+l[3]
        local_sum = 0.
        for (i,j,k) in PERMS
            a,b,c = logadd(lp,l[i]),l[j],logadd(lq,l[k])
            u,v,w = logexpgap(a),logexpgap(b),logexpgap(c)
            logs = (-exp(lt),u-exp(b)-exp(c),v-exp(c),w)
            local_sum += exp(jac-(u+v+w))*wp_at(logs,trees,grid,work)
        end
        value += wx*wy*local_sum
    end
    wt*value
end

function wp_volume(n::Int,grid; order=14)
    n>=1 && order>=2 || throw(ArgumentError("expected n ≥ 1 and order ≥ 2"))
    trees = gap_trees()
    rule = [((1+x)/2,w) for (x,w) in gauss(order)]
    outer = log_rule(rule,Inf)
    sums = zeros(length(outer))
    Threads.@threads for k in eachindex(outer)
        lt,wt = outer[k]
        work = ntuple(_->similar(grid.nodes),3)
        t = exp(lt)
        # Work with contact fractions to retain information for t→0.
        if lt < -33
            node(j) = sinpi(j/(2n))^2
            f = [node(j) for j in 0:n]
        else
            h = aspect(t)
            f = [first(contact(n,j,t,h))/t for j in 0:n]
        end
        total = 0.
        for j in 0:(n-1)÷2
            lp = lt+log(f[j+1])
            lq = lt+log(f[n-j])
            ld = lt+log(f[j+2]-f[j+1])
            total += (2j+1==n ? 1 : 2)*wp_triangle(lt,wt,lp,lq,ld,rule,trees,grid,work)
        end
        sums[k] = total
    end
    sum(sums)
end
