# CUE(6) on a cyclically labelled chamber, with angles halved.
# The list of eigenvalues is 1, exp(2ia), exp(2ib), ..., exp(2ie).
# These probabilities also apply to Haar SU(6) after a common rotation.
module HaarOne
using LinearAlgebra
include("genus_one.jl")

function rule(n)
    n >= 2 || throw(ArgumentError("Gauss order must be at least 2"))
    r = eigen(SymTridiagonal(zeros(n),[k/sqrt(4k^2-1) for k=1:n-1]))
    [((r.values[i]+1)/2,r.vectors[1,i]^2) for i in 1:n]
end

# W(s) = |p(exp(2is))|², with roots at the four fixed points.
# Return its nonnegative Fourier coefficients w_j, j = 0,...,4.
function weights(a,d,e)
    x,y,z = cis(2a),cis(2d),cis(2e)
    s = x+y+z
    t = x*y+y*z+z*x
    v = x*y*z
    c = (v,-v-t,s+t,-s-1,one(x))
    ntuple(5) do j
        f = zero(x)
        @inbounds for k=1:6-j
            f += c[j+k-1]*conj(c[k])
        end
        f
    end
end

# (sin(x)/x - 1)/x², via Taylor near 0.
@inline function sinc_correction(x)
    abs(x) > .5 && return (sin(x)/x - 1)/(x*x)
    evalpoly(x*x,(-1/6,1/120,-1/5040,1/362880,-1/39916800,
                  1/6227020800,-1/1307674368000,1/355687428096000))
end

# Near a multiple collision the Fourier coefficients can cancel even
# after centering. Re-evaluate the two moments using the factored weight.
const LOCAL_RULE = Tuple(rule(12))
function local_triangle(l,r,a,d,e)
    h = r-l
    ss = sc = cc = 0.
    for (x,w) in LOCAL_RULE
        t = l+h*x
        v = w*(16sin(t)*sin((l-a)+h*x)*sin((d-r)+h*(1-x))*sin(e-t))^2
        s,c = sincos(h*(x-.5))
        ss += v*s*s
        sc += v*s*c
        cc += v*c*c
    end
    4h*h*(ss*cc-sc*sc)
end

# Exact integration of the ordered pair l<b<c<r with density
# 4sin²(b-c)W(b)W(c). Center the complex first moment at (l+r)/2
# and remove a common factor h⁴ before subtracting almost equal terms.
function triangle(l,r,w,a,d,e)
    h = r-l
    phase = cis(l+r)
    g = ntuple(i->(i-1)^2*sinc_correction((i-1)*h),6)
    m = real(w[1])
    u = -m*g[2]
    v = 0.
    z = phase
    for j in 2:5
        term = w[j]*z
        m += 2real(term)*muladd(h*h,g[j],1.)
        u += real(term)*(2g[j]-g[j+1]-g[j-1])
        v += imag(term)*(g[j+1]-g[j-1])
        z *= phase
    end
    # m=M0/h, u=(M0-Re M1)/h³, v=Im M1/h³ after centering.
    val = 2m*u-h*h*(u*u+v*v)
    if m < 1e-5 || val < 0
        return local_triangle(l,r,a,d,e)
    end
    h^4*val
end

# x(s) = sin(s)/sin(e-s), t = log(x(d)/x(a)).
# Use the anchor gaps directly for the near-endpoint factors.
function cells(a,q,r,n)
    d = a+q
    e = d+r
    w = weights(a,d,e)
    n==1 && return triangle(a,d,w,a,d,e)
    t = log1p(sin(q)*sin(e)/(sin(a)*sin(r)))
    h = GenusOne.aspect(t)
    b = a
    mass = 0.
    for j in 1:n-1
        left = first(GenusOne.contact(n,j,t,h))
        # sin(c-a)/sin(d-c) = L/R, exactly at the j-th contact.
        L = -expm1(-left)*sin(q+r)
        R = expm1(t-left)*sin(r)
        c = a + atan(L*sin(q), R+L*cos(q))
        mass += triangle(b,c,w,a,d,e)
        b = c
    end
    mass+triangle(b,d,w,a,d,e)
end

# Remaining three variables: q=d-a, r=e-d. Reflection a↔r is an
# isometry of the chamber leaving both integrands invariant.
function integrate(f,order)
    G = rule(order)
    rows = zeros(order)
    Threads.@threads for i in eachindex(G)
        x,wx = G[i]
        q = pi*x
        t = pi-q
        subtotal = 0.
        for (y,wy) in G,(z,wz) in G
            p = t*y
            a = p*z*z/2
            r = p-a
            jac = 2t*p*z
            vand = (64sin(a)*sin(q)*sin(r)*sin(a+q)*sin(q+r)*sin(p+q))^2
            subtotal += jac*wy*wz*vand*f(a,q,r)
        end
        rows[i] = subtotal*wx/(6pi^4)
    end
    sum(rows)
end

"""Probability of genus one for a positive degree in the equal-weight problem."""
function probability(n::Int; order::Int=32)
    n >= 1 || throw(ArgumentError("degree must be positive"))
    integrate((a,q,r)->cells(a,q,r,n),order)
end

# Conditional limit of n³ times the ordered-pair mass. The prefactor
# 1/3 comes from integrating 4(v-u)² on 0<u<v<1.
function limiting(a,q,r,inner)
    d = a+q
    e = d+r
    t = log1p(sin(q)*sin(e)/(sin(a)*sin(r)))
    K = (pi/2)*exp(-GenusOne.logagm(0.,-t/2))
    factor = 2K/sqrt(sin(d)*sin(q+r))
    s = 0.
    for (x,w) in inner
        y = q*x
        p = sin(a+y)*sin(y)*sin(q-y)*sin(q+r-y)
        s += w*p^5*sqrt(p)
    end
    (4.0^8/3)*factor^3*q*s
end

"""Leading coefficient C₁ in probability(n) ∼ C₁/n³."""
function coefficient(; order::Int=32)
    inner = [(sinpi(x/2)^2,w*pi/2*sinpi(x)) for (x,w) in rule(2order)]
    integrate((a,q,r)->limiting(a,q,r,inner),order)
end

function limiting2(a,q,r,inner)
    d = a+q
    e = d+r
    t = log1p(sin(q)*sin(e)/(sin(a)*sin(r)))
    K = (pi/2)*exp(-GenusOne.logagm(0.,-t/2))
    factor = 2K/sqrt(sin(d)*sin(q+r))
    s = 0.
    for (x,w) in inner
        y = q*x
        s1,c1 = sincos(a+y)
        s2,c2 = sincos(y)
        s3,c3 = sincos(q-y)
        s4,c4 = sincos(q+r-y)
        p = s1*s2*s3*s4
        dp = (c1*s2+s1*c2)*s3*s4 - s1*s2*(c3*s4+s3*c4)
        s += w*p^4*sqrt(p)*(191dp^2/48+p^2/3)
    end
    (2*4.0^8/15)*factor^5*q*s
end

"""Positive coefficient of the correction −D₁/n⁵."""
function coefficient2(; order::Int=32)
    inner = [(sinpi(x/2)^2,w*pi/2*sinpi(x)) for (x,w) in rule(2order)]
    integrate((a,q,r)->limiting2(a,q,r,inner),order)
end

end
