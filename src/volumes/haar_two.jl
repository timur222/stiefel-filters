# Integrals over the genus-two region of the three-band CUE chamber.
# See docs/volumes-haar.md. Angles in the Weyl formula are full angles.
module HaarTwo
using LinearAlgebra
include("genus.jl")
include("genus_one.jl")

function rule(n)
    n>=2 || throw(ArgumentError("order must be at least two"))
    q = eigen(SymTridiagonal(zeros(n),[k/sqrt(4k^2-1) for k=1:n-1]))
    [((x+1)/2,q.vectors[1,j]^2) for (j,x) in enumerate(q.values)]
end

# Half-angle z in (0,π), log radius λ on the orbit of the two anchors.
# Shape coordinates are A=exp(-t), B=exp(-r), C=exp(-s), D=1.
# Use δ=π-z to evaluate cosh(λ-p)+cos(z) near 0 without cancellation.
function orbit(t,quad)
    N = length(quad)
    sigma = .5tanh(t/2)
    width = .55tanh(t)
    h = Vector{Float64}(undef,N)
    p = similar(h)
    v = zeros(N,N)
    w = zeros(N,N)
    for (j,(x,wx)) in enumerate(quad)
        f = tanpi(x/2)
        u = sigma*f
        v0 = u^2/(1+u^2)
        sinz = 2u/(1+u^2)
        dz = pi*sigma*(1+f^2)/(1+u^2)
        h[j] = 2v0
        p[j] = wx*dz*sinz^34
    end
    lambdas = similar(h)
    for (i,(x,wx)) in enumerate(quad)
        lambdas[i] = l = t*x+width/2*log(x/(1-x))
        jac = t+width/(2x*(1-x))
        a,b = 2sinh(l/2)^2,2sinh((l-t)/2)^2
        for j in 1:N
            w[j,i] = jac*wx*p[j]/((a+h[j])*(b+h[j]))^6
        end
    end
    (;h,w,lambdas,v)
end
@inline gap(x) = -expm1(-x)

# Precompute the factor independent of C.
function fix_b!(o,r)
    @inbounds for i in eachindex(o.lambdas)
        a = 2sinh((o.lambdas[i]-r)/2)^2
        @simd for j in eachindex(o.h)
            o.v[j,i] = o.w[j,i]/(a+o.h[j])^6
        end
    end
end

function density(o,t,r,s)
    z = 0.
    @inbounds for i in eachindex(o.lambdas)
        a = 2sinh((o.lambdas[i]-s)/2)^2
        k = 0.
        @simd for j in eachindex(o.h)
            k += o.v[j,i]/(a+o.h[j])^6
        end
        z += k
    end
    delta = gap(t)*gap(r)*gap(s)*gap(t-r)*gap(t-s)*gap(r-s)
    64/(6pi^5)*exp(3t+r-s)*delta^2*z
end

# Solve the monotone equation for the left-plate mass. The branch
# starts at C=B with height F(B), tending to 1 as C approaches D.
function anchor(t,r,level)
    a = -t
    l = -r+log(gap(t-r))
    rem = log(gap(r))
    lo,hi = -64.0-2t,64.0+2t
    for _ in 1:46
        u = (lo+hi)/2
        g,x = rem-_bgsoft(-u),rem-_bgsoft(u)
        left = first(_bgflux(a,l,g,x))
        if left < level
            lo = u
        else
            hi = u
        end
    end
    u = (lo+hi)/2
    g,x = rem-_bgsoft(-u),rem-_bgsoft(u)
    c = _bgplus(-r,g)
    upper = min(r,max(0.,-c))
    # ξ=c-exp(cx) and the two moments of the right-hand plate.
    j0,j1 = _bginterval((-r,l,rem),(c,_bgplus(l,g),x))
    cx = g-_bgsoft(j1-j0)
    p,q = (c,_bgplus(l,g),g),(0.,_bgplus(l,rem),rem)
    dx = _bgplus(x,cx)
    u0,u1 = _bginterval(p,q)
    right = _bgplus(u0+cx,u1+dx)
    (;x,c,upper,cx,p,q,dx,right)
end

# The height H of the left plate increases from n*F(B) to n.
# At H=m, continue from c to the first point C of mass 1 on [c,1].
# Return the admissible range of s=-log(C), in ascending order.
function interval(t,r,n,m)
    z = anchor(t,r,m/n)
    (;upper,p,q,cx,dx,c,x) = z
    m==n-1 && return 0.,upper
    goal = z.right-log(n-m)
    lo,hi = -64.0-2t,64.0+2t
    for _ in 1:46
        u = (lo+hi)/2
        u0,u1 = _bginterval(p,q,u)
        if (u0 == -Inf && u1 == -Inf) || _bgplus(u0+cx,u1+dx) < goal
            lo = u
        else
            hi = u
        end
    end
    lower = -_bgplus(c,x-_bgsoft(-(lo+hi)/2))
    min(upper,max(0.,lower)),upper
end

function layer(t,n,quad,oq)
    o = orbit(t,oq)
    h = GenusOne.aspect(t)
    result = 0.
    for m in 1:n-1
        width = first(GenusOne.contact(n,m,t,h))
        part = 0.
        for (u,w) in quad
            r = t-u*width
            lo,hi = interval(t,r,n,m)
            fix_b!(o,r)
            val = 0.
            for (v,q) in quad
                val += q*density(o,t,r,lo+v*(hi-lo))
            end
            part += w*(hi-lo)*val
        end
        result += width*part
    end
    # Inversion x↦A/x interchanges the left- and right-anchored families.
    2result
end

function probability(n::Int; order=16,orbit_order=40,cutoff=16.)
    n>=1 || throw(ArgumentError("expected n ≥ 1"))
    n==1 && return 0.
    0<cutoff<=32 || throw(ArgumentError("expected 0 < cutoff ≤ 32"))
    quad = rule(order)
    oq = rule(orbit_order)
    outer = rule(2order)
    terms = zeros(length(outer))
    Threads.@threads :dynamic for i in eachindex(outer)
        u,w = outer[i]
        t = cutoff*u^2
        terms[i] = 2cutoff*u*w*layer(t,n,quad,oq)
    end
    sum(terms)
end

# h′(c)/f_c² = π T_C/G_C in the notation of docs/volumes-haar-asymptotics.md.
function ratio(A,B,C,r)
    gap = neg = 0.0
    k = sqrt(A)
    @inbounds for (s,w) in r
        x = B+(C-B)*s
        b = 1-s
        gap += w*b/sqrt(x*(x-A)*(1-x))
        j = k*s
        neg += w*sqrt((C*b+j)/((A*b+j)*(B*b+j)*(b+j)))
    end
    pi*sqrt(k)*neg/((C-B)*gap)
end

# Angles a through e scaled to [0,1]. Each product of sines adds the
# Vandermonde factors for one more angle. The final 1/2 is for C₂.
function coefficient(;order=16,inner_order=44)
    n,m = order,inner_order
    r=rule(n)
    nodes=[(sinpi(t/2)^2,w) for (t,w) in rule(m)]
    sums=zeros(n)
    Threads.@threads for j in eachindex(r)
        e,we=r[j]
        total=0.
        for (sd,wd) in r
            d=e*sd
            t=sinpi(e-d)/sinpi(d)
            vd=sinpi(d)*sinpi(e-d)*sinpi(e)
            for (sc,wc) in r
                c=d*sc
                C=t*sinpi(c)/sinpi(e-c)
                vc=vd*sinpi(c)*sinpi(d-c)*sinpi(e-c)
                for (sb,wb) in r
                    b=c*sb
                    B=t*sinpi(b)/sinpi(e-b)
                    vb=vc*sinpi(b)*sinpi(c-b)*sinpi(d-b)*sinpi(e-b)
                    s=0.
                    for (sa,wa) in r
                        a=b*sa
                        A=t*sinpi(a)/sinpi(e-a)
                        va=sinpi(a)*sinpi(b-a)*sinpi(c-a)*sinpi(d-a)*sinpi(e-a)
                        s+=wa*va^2*ratio(A,B,C,nodes)
                    end
                    total+=s*vb^2*e*d*c*b*wd*wc*wb
                end
            end
        end
        sums[j]=we*total
    end
    2.0^30/12 * sum(sums)
end

end
