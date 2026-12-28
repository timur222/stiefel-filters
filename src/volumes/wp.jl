using LinearAlgebra

# Accessory parameters in logarithms of consecutive gaps. One puncture
# is at infinity. Fix the scale by holding the last log gap constant.
# On each finite interval t=log((x-a)/(b-x)). The transformed equation
# is u''=V u; its solutions have affine asymptotes at both ends.
struct WPNode{N}
    base::Float64
    grad::NTuple{N,Float64}
end

# For the last transfer, differentiate V at fixed accessory parameters
# with respect to the logarithms. The ratios r[j] are homogeneous of
# degree zero, so the i-th derivative follows from the other ones.
function wp_node(base,grad,r,i,gaps,ab,params::Nothing)
    WPNode(base,grad)
end

function wp_node(base,grad::NTuple{N,Float64},r,i,gaps,ab,params::Vector{Float64}) where N
    for j in 1:N
        base += params[j]*grad[j]
    end
    dl = ntuple(_->0.,Val(N))
    for j in 1:N+2
        (j==i || j==i+1) && continue
        a = (r[j] + (j>1 ? params[j-1]*r[j-1] : 0.) +
                    (j<=N+1 ? params[j]*r[j+1] : 0.))/2
        ks = j<i ? (j:i-1) : (i+1:j-1)
        for k in ks
            f = (j<i ? 1 : -1)*r[j]*r[j]*a*(gaps[k]/(ab*gaps[i]))
            dl = wp_addlog(dl,k,i,f)
        end
    end
    WPNode(base,dl)
end
@inline wp_addlog(dl::NTuple{N,Float64},k,i,f) where N =
    ntuple(l->dl[l]+(l==k ? f : (l==i ? -f : 0.)),Val(N))

function wp_coefficients(logs, ::Val{N}, h, params=nothing) where N
    gaps = exp.(logs)
    intervals = Vector{Tuple{Int,Vector{WPNode{N}}}}()
    for i in 1:N+1
        nl = ceil(Int, (31+max(0.,logs[i]-logs[max(1,i-1)]))/h)
        nr = ceil(Int, (31+max(0.,logs[i]-logs[min(N+1,i+1)]))/h)
        data = Vector{WPNode{N}}(undef,1+nl+nr)
        for k in -nl:nr
            a = 1/(1+exp(k*h))
            b = 1/(1+exp(-k*h))
            r = ntuple(Val(N+2)) do j
                # z'/(z-x_j); no subtraction of nearly equal endpoints
                if j == i
                    a
                elseif j == i+1
                    -b
                elseif j < i
                    d = b*gaps[i]
                    for l in j:i-1
                        d += gaps[l]
                    end
                    a*b*gaps[i]/d
                else
                    d = a*gaps[i]
                    for l in i+1:j-1
                        d += gaps[l]
                    end
                    -a*b*gaps[i]/d
                end
            end
            base = a*b/2
            for j in 1:N+2
                if j != i && j != i+1
                    base -= r[j]^2/4
                end
            end
            base += (N+1)*r[end-1]*r[end]/4
            grad = ntuple(j->(r[end-1]*r[end]-r[j]*r[j+1])/2, Val(N))
            data[nl+k+1] = wp_node(base,grad,r,i,gaps,a*b,params)
        end
        push!(intervals,(nl,data))
    end
    intervals
end

@inline wp_moment(g,c,s::NTuple{N,Float64}) where N =
    ntuple(j->muladd(g[j],c,s[j]),Val(N))

function wp_transfer(iv, q, h, ::Val{N}, ubuf) where N
    nl,nodes = iv
    resize!(ubuf,length(nodes))
    u,du=1.,0.
    positive = true
    @inbounds for k in eachindex(nodes)
        node=nodes[k]
        V = node.base
        for j in 1:N
            V = muladd(node.grad[j],q[j],V)
        end
        f = 1/(1-h*h*V/12)
        kick = h*f*V
        ubuf[k]=u
        du = muladd(kick,u,du)
        u = muladd(h,du,u)
        positive &= u>0
    end
    # Start a second solution at the right end. Forming it instead as
    # E*u-B*v would subtract large, nearly equal terms in a long neck.
    ur,dur=1.,0.
    s0=s1=s2=ntuple(i->0.,Val(N))
    @inbounds for k=length(nodes):-1:1
        node=nodes[k]
        V = node.base
        for j in 1:N
            V = muladd(node.grad[j],q[j],V)
        end
        f = 1/(1-h*h*V/12)
        kick = h*f*V
        c=h*f*f
        s0 = wp_moment(node.grad,c*ubuf[k]*ubuf[k],s0)
        s1 = wp_moment(node.grad,c*ubuf[k]*ur,s1)
        s2 = wp_moment(node.grad,c*ur*ur,s2)
        dur = muladd(kick,ur,dur)
        ur = muladd(h,dur,ur)
        positive &= ur>0
    end
    # In the reverse sweep dur measures slope towards the left. The
    # discrete Wronskian gives dur = du after all kicks.
    wp_scatter(ur/dur-(nl+1)*h, u/du-(length(nodes)-nl)*h, du, positive, s0,s1,s2, Val(N))
end

function wp_scatter(left,right,du,positive,s0,s1,s2,::Val{N}) where N
    dl = ntuple(j->-s2[j]/du^2,Val(N))
    dr = ntuple(j->-s0[j]/du^2,Val(N))
    dw = ntuple(j->s1[j]/du,Val(N))
    (;left,right,logw=log(abs(du)),dl,dr,dw,ok=positive && du>0)
end

function wp_residual(logs, coeffs, q, h, order::Val{N}, ubuf=Float64[]) where N
    t = [wp_transfer(iv,q,h,order,ubuf) for iv in coeffs]
    F = [logs[i]-logs[i+1]+t[i].right-t[i+1].left for i=1:N]
    W = [v.logw for v in t]
    Fq = [t[i].dr[j]-t[i+1].dl[j] for i=1:N,j=1:N]
    Wq = [t[i].dw[j] for i=1:N+1,j=1:N]
    (;F,W,Fq,Wq,ok=all(v.ok for v in t))
end

function wp_solve(logs, q, h, order; verbose=false)
    coeffs = wp_coefficients(logs, order, h)
    ubuf = Float64[]
    t = wp_residual(logs,coeffs,q,h,order,ubuf)
    t.ok || return nothing
    for _ in 1:35
        err = norm(t.F,Inf)
        verbose && println((q,err,t.W))
        err < 2e-8 && return (q,t)
        step = t.Fq \ t.F
        found = false
        for j in 0:20
            q1 = q - step*2.0^(-j)
            t1 = wp_residual(logs,coeffs,q1,h,order,ubuf)
            if t1.ok && norm(t1.F,Inf) < err
                found = true
                q,t = q1,t1
                break
            end
        end
        found || return nothing
    end
    nothing
end

function wp_metric(logs; h=.15, verbose=false,strict=true)
    l = Float64.(collect(logs))
    (2 <= length(l) <= 4 && all(isfinite,l) && maximum(l)-minimum(l) < 630) ||
        throw(ArgumentError("WP grid expects 2 to 4 finite log gaps spanning less than 630"))
    result=wp_metric_at(l .- maximum(l),h,verbose,Val(length(l)-1))
    strict && isnothing(result) && error("WP solve failed at $logs")
    result
end

function wp_metric_at(logs,h,verbose,order::Val{n}) where n
    q = fill(-0.5,n)
    # sum(q) incl. the dependent coefficient is -(n+1)/2
    s = wp_solve(logs,q,h,order;verbose)
    if isnothing(s)
        # Continue from the regular finite grid in small steps.
        for count in (8,32)
            q .= -.5
            for i in 1:count
                s = wp_solve(logs*(i/count),q,h,order;verbose)
                isnothing(s) && break
                q = first(s)
            end
            !isnothing(s) && break
        end
    end
    isnothing(s) && return nothing
    q,t = s
    coeffs = wp_coefficients(logs,order,h,[q; -(n+1)/2-sum(q)])
    dx = wp_residual(logs,coeffs,zeros(n),h,order)
    Fx,Wx = dx.Fq,dx.Wq
    for j in 1:n
        Fx[j,j] += 1
        j>1 && (Fx[j-1,j] -= 1)
    end
    Jre = -(t.Fq \ Fx)
    Jim = -(t.Wq \ Wx)
    G = pi*(Jre-Jim)
    (;G,q,skew=norm(G-G'),residual=norm(t.Wq*Jim+Wx),W=t.W)
end

# Rotate punctures using z -> -1/(z-x_1). The cell form (product of
# independent log gap differentials) is invariant in absolute value.
function rotate_gaps(l)
    b = accumulate((a,b)->max(a,b)+log1p(exp(-abs(a-b))),l)
    m = length(l)
    out = [l[k+1]-b[k]-b[k+1] for k=1:m-1]
    push!(out,-b[m])
    out .- maximum(out)
end

# Re-mark the same surface when a long cylinder makes the shooting
# equations ill-conditioned. Do not silently drop any quadrature node.
function wp_density(logs; h=.16)
    l = Float64.(collect(logs))
    for step in (h,h/2)
        for _ in 1:length(l)+2
            a = wp_metric(l; h=step, strict=false)
            if !isnothing(a) && a.skew<5e-7 && a.residual<5e-7
                G = Symmetric((a.G+a.G')/2)
                if isposdef(G)
                    return sqrt(det(G))
                end
            end
            l = rotate_gaps(l)
        end
    end
    error("WP quality check failed at $logs")
end
