# Genus-one contact positions and hyperbolic volumes. Standard libraries only.
# See docs/volumes-genus-one.md for the width and theta conventions.
module GenusOne
using LinearAlgebra
include("klein.jl")
include("genus_one_wp.jl")
const CATALAN = 0.91596559417721901505

# Logarithmic arithmetic-geometric mean, including extremely thin rectangles.
function logagm(a,b)
    for _ in 1:32
        abs(a-b) <= 2eps(Float64)*max(1.,abs(a),abs(b)) && return (a+b)/2
        a,b = max(a,b)+log1p(exp(-abs(a-b)))-log(2.), (a+b)/2
    end
    error("AGM iteration did not converge")
end

# Input t=log(D/A). Output h=n*tau/2 for rectangles of width two.
function aspect(t)
    isfinite(t) && t>0 || throw(ArgumentError("log(D/A) must be finite and positive"))
    exp(logagm(0.,log(-expm1(-t))/2)-logagm(0.,-t/2))
end

# Theta with the leading Gaussian divided out, and its log derivative in p=pi*h.
function reduced_theta(a,p)
    x,y = 1.,0.
    for m in 1:5
        l,r = m*(m-2a),m*(m+2a)
        u,v = exp(-p*l),exp(-p*r)
        x += u+v
        y -= l*u+r*v
    end
    log(x),y/x
end

# Log of X(s)/A and its derivative in p, for p >= pi.
function high(s,p)
    v0,d0 = reduced_theta(0.,p)
    v1,d1 = reduced_theta(.5,p)
    va,da = reduced_theta((1-s)/2,p)
    vb,db = reduced_theta(s/2,p)
    p*s+2*((va-v1)+(v0-vb)),s+2*((da-d1)+(d0-db))
end

# Jacobi product, q <= exp(-pi). Returns a positive sum and q*d/dq.
function low(s,q)
    a,d = 0.,0.
    r = q
    for m in 1:2:15
        f = 16sinpi(m*s/2)^2*r/(1-r*r)
        a += f/m
        d += f*(1+r*r)/(1-r*r)
        r *= q*q
    end
    a,d
end

function logspan(h)
    isfinite(h) && h>0 || throw(ArgumentError("height/width must be finite and positive"))
    t = first(h<1 ? low(1.,exp(-pi/h)) : high(1.,pi*h))
    isfinite(t) && t>0 || throw(ArgumentError("log(D/A) outside Float64 range"))
    t
end

# Return log(X_j/A) and d log(X_j/A) / dt.
function contact(n::Int,j::Int,t,h=aspect(t))
    0 <= j <= n && n>=1 || throw(ArgumentError("expected n ≥ 1 and 0 ≤ j ≤ n"))
    j==0 && return (0.,0.)
    j==n && return (t,1.)
    2j==n && return (t/2,.5)
    2j>n && return (t,1.) .- contact(n,n-j,t,h)
    if h < 1.
        q = exp(-pi/h)
        v,d = low(j/n,q)
        w,e = low(1.,q)
    else
        v,d = high(j/n,pi*h)
        w,e = high(1.,pi*h)
    end
    t*(v/w),d/e
end

function lognodes(n::Int,t)
    n>=1 || throw(ArgumentError("expected n ≥ 1"))
    h = aspect(t)
    # D=1. Symmetry gives log(X_j/D) = -log(X_(n-j)/A).
    [-first(contact(n,n-j,t,h)) for j in 0:n]
end

# Boundary B=X_j, D=1. The two independent arguments are t=log(D/A)
# and z=log(D/C). Supply y=log(C/B) directly near the diagonal.
function boundary(t,r,dr,y,z)
    f(a) = log(-expm1(-a))
    df(a) = inv(expm1(a))
    # Add (z/r)*r'(t) times the z-column to the t-column. This leaves
    # the flux determinant unchanged and avoids cancellation when y→0.
    dz = dr*z/r
    dy = dr*y/r
    x12 = (-t,-1.,0.)
    x13 = (-r,-dr,0.)
    x14 = (-z,-dz,-1.)
    x15 = (0.,0.,0.)
    x23 = (-r+f(t-r),-dr+(1-dr)*df(t-r),0.)
    x24 = (-z+f(t-z),-dz+(1-dz)*df(t-z),-1-df(t-z))
    x25 = (f(t),df(t),0.)
    x34 = (-z+f(y),-dz+dy*df(y),-1-df(y))
    x35 = (f(r),dr*df(r),0.)
    x45 = (f(z),dz*df(z),df(z))
    klein_distances(x12,x13,x14,x15,x23,x24,x25,x34,x35,x45)
end

# One boundary patch and its reflection together, with the factor 2 included.
function surface(t,n,j,rule,close)
    h = aspect(t)
    r,dr = contact(n,n-j,t,h)
    zmin = first(contact(n,n-j-1,t,h))
    width = r-zmin
    width>0 && t>r || error("unresolved contact at t=$t and j=$j")
    value = 0.
    for (s,sc,weight) in rule
        y,z = width*sc,zmin+width*s
        (u,v,w),(ut,uz),(vt,vz),(wt,wz) = boundary(t,r,dr,y,z)
        if close
            # At the cutoff, join the projected curve on u+w=1 to w=1.
            area = 2u-2u*u-v*v
            area>0 || error("projected curve outside Klein ball, increase cutoff")
            f = (u*vz-v*uz)*log1p((u*u+v*v)/area)/(2*(u*u+v*v))
        else
            f = ((v*ut-u*vt)*wz+(u*vz-v*uz)*wt)/((1-w*w)*(1-u*u-v*v-w*w))
        end
        value += weight*f
    end
    width*value
end

function hyperbolic(n::Int; order=32,cutoff=96.)
    n>=1 && order>=2 && isfinite(cutoff) && cutoff>0 ||
        throw(ArgumentError("expected n ≥ 1, order ≥ 2 and a positive cutoff"))
    n==1 && return CATALAN
    # Cubic changes remove cube-root endpoint singularities. For the
    # two z endpoints use separate panels, keeping the small gap positive.
    rule = [(((1+t)/2)^3,3((1+t)/2)^2*w) for (t,w) in gauss(order)]
    inner = [(s/2,1-s/2,w/2) for (s,w) in rule]
    append!(inner,[(1-s/2,s/2,w/2) for (s,w) in rule])
    sums = zeros(order+1,n-1)
    Threads.@threads :dynamic for idx in eachindex(sums)
        i,j = Tuple(CartesianIndices(sums)[idx])
        T = cutoff*n
        close = i==order+1
        t,w = close ? (T,1.) : T .* rule[i]
        sums[idx] = w*surface(t,n,j,inner,close)
    end
    CATALAN - sum(sums)
end

end
