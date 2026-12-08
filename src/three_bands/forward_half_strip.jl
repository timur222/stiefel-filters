module ForwardHalfStrip

include("../four_bands/StiefelFourBands.jl")
import .StiefelFourBands as E
include("circle_welding.jl")
using .CircleWelding: circle_maps
using LinearAlgebra: eigvals

export forward_welding, band_endpoints, band_log_gaps, central_point, rectangle_point,
       physical_point, seam_residuals

# Local coordinates use rectangles of width one. The left rectangle is
# attached at Im(w)=kπ and the right rectangle at Im(w)=0.
function rectangle_sphere_edge(x, height)
    x == 0 && return 0.0
    x == 1 && return 1.0
    height > 12 && return sinpi(x/2)^2
    (1+real(E.elliptic_value(2x-1,2height)))/2
end

function rectangle_edge(delta, level, width)
    # delta = t-1; write the incomplete elliptic integral without acosh(1+delta).
    v = clamp(delta*(2+delta)/((level-1)*(level+1)),0.,1.)
    sqrt(v)*E._zolo_rf(1-v,(1+delta)^2,1.)/width
end

function rectangle(tiles, level, seam)
    width = E._zolo_rf(0.,level^2,1.)
    tileheight = 2E._zolo_rf(0.,1-inv(level)^2,1.)/(level*width)
    height = tiles*tileheight
    endpoint = rectangle_edge(seam-1,level,width)
    beta = rectangle_sphere_edge(endpoint,height)
    (; tiles,level,seam,width,tileheight,height,beta)
end

# Small inverse of J(v)=(2-v-1/v)/4, with (1-2J)=a/b. The bank
# chooses a trace at real points of the cut. b=0 denotes the sphere pole.
function slit_root(a,b,bank)
    iszero(b) && return 0.0im
    if abs(b) < 0.5abs(a)
        t = b/a
        return t/(1+sqrt(1-t*t))
    end
    z = complex(a/b)
    isreal(z) && abs(real(z)) <= 1 && return cis(bank*acos(real(z)))
    inv(z+sqrt(z-1)*sqrt(z+1))
end

root_at(port, offset) = slit_root(port.span-2offset,port.span,sign(port.span))
shift(port,u) = (port.span/4)*evalpoly(u,port.correction)
exterior(port,z) = z+shift(port,root_at(port,z-port.start))
interior(port,u) = port.start+port.span*(0.5-evalpoly(u,port.maps.inside)/4)

# Divided difference of the first exterior map in the original Z-coordinate.
# This stays well conditioned when the second slit has length O(k^(-2)).
function polynomial_secant(coeff,u,v)
    value = last(coeff)
    slope = zero(u+v)
    for j in length(coeff)-1:-1:1
        slope = value+v*slope
        value = coeff[j]+u*value
    end
    slope
end

divided(port,u,v) = 1 + (u*v)/(1-u*v)*polynomial_secant(port.correction,u,v)

function angle_at(r,k,rect)
    a = acosh(rect.seam)
    x = (2.0k)*asinh(sqrt(r)*sinh(a/(2.0k)))
    d = rectangle_edge(2sinh(x/2)^2,rect.level,rect.width)
    2asin(sqrt(clamp(rectangle_sphere_edge(d,rect.height)/rect.beta,0.,1.)))
end

function port(start, span, gamma, order, samples)
    maps = circle_maps((;gamma),order,samples)
    correction = [0.; -maps.outside]
    correction[2] += 1
    (; start,span,gamma,maps,correction)
end

function transported_inverse(target, secant, full)
    lo, hi = 0., 1.
    for _ in 1:56
        mid = (lo+hi)/2
        mid*secant(mid) < target*full ? (lo=mid) : (hi=mid)
    end
    (lo+hi)/2
end

"""
    forward_welding(mleft,k,mright; levels=(8,10), seams=(7,7), lambda=0.5, order=24)

Sew two rectangular blocks to the half-strip of height kπ. Band endpoints
are outputs. The denominator degree is 2(mleft+k+mright). All maps are
normalized by U(Z)=Z+O(1/Z) at the infinite end, Z=cosh(w/k).
"""
function forward_welding(ml::Int,k::Int,mr::Int; levels=(8.,10.), seams=(7.,7.),
                         lambda=0.5, order=24, samples=6order+1)
    ml>0 && mr>0 && k>=BigInt(ml)+mr || throw(ArgumentError("need positive tile counts and k ≥ mleft + mright"))
    length(levels)==length(seams)==2 || throw(ArgumentError("supply two levels and two seam ends"))
    all(j -> isfinite(levels[j]) && 1<seams[j]<=levels[j],1:2) ||
        throw(ArgumentError("each seam must satisfy 1 < seam ≤ level < infinity"))
    isfinite(lambda) && lambda>0 || throw(ArgumentError("lambda must be finite and positive"))
    order>=1 || throw(ArgumentError("the Fourier order must be positive"))
    left = rectangle(ml,Float64(levels[1]),Float64(seams[1]))
    right = rectangle(mr,Float64(levels[2]),Float64(seams[2]))
    ell(r) = 2sinh(acosh(r.seam)/(2.0k))^2
    first_angle(t) = copysign(angle_at(sin(t/2)^2,k,left),t)
    first = port(-1.,-ell(left),first_angle,order,samples)
    ellright = ell(right)
    u0 = root_at(first,2.)
    secant(s) = divided(first,u0,root_at(first,2+ellright*s))
    full = secant(1.)
    function second_angle(t)
        r = transported_inverse(sin(t/2)^2,secant,full)
        copysign(angle_at(r,k,right),t)
    end
    second = port(1+shift(first,u0),ellright*full,second_angle,order,samples)
    (; left,right,k,lambda=Float64(lambda),first,second,u0)
end

function seam_residuals(f; samples=4length(f.first.maps.inside)+1)
    map((f.first,f.second)) do port
        maximum(1:samples) do i
            t = 2π*((i-0.37)/samples-0.5)
            u, v = cis(port.gamma(t)),cis(t)
            abs(evalpoly(u,port.maps.inside)-v-evalpoly(inv(v),port.maps.outside)/v)
        end
    end
end

"""Parametric (z,R(z)) in the central chart at w=x+iπ(tile+phase), 0≤phase≤1."""
function central_point(f,x::Real,tile::Int,phase::Real)
    isfinite(x) && x>=0 && 0<=tile<f.k && 0<=phase<=1 || throw(ArgumentError("point outside half-strip"))
    q = exp(-2.0x)*cispi(-2phase)
    value = 4q/(4q+f.lambda*(1+q)^2)
    x/f.k > log(floatmax(Float64))+log(2.) && return (; z=complex(Inf),value)
    # Offsets from both 1 and -1 are computed without subtracting nearly equal numbers.
    scale = 2.0*f.k
    if tile==0 && phase==0
        right = 2sinh(x/scale)^2
        left = 2+right
    elseif tile==f.k-1 && phase==1
        left = -2sinh(x/scale)^2
        right = left-2
    else
        right = 2sinh(complex(x/scale, π*((tile+phase)/scale)))^2
        left = -2sinh(complex(x/scale, -π*((f.k-1-tile+(1-phase))/scale)))^2
    end
    u = root_at(f.first,left)
    offset = right*divided(f.first,f.u0,u)
    z = f.second.start+offset+shift(f.second,root_at(f.second,offset))
    (; z,value)
end

# The Jacobi chart on the whole block is needed only in sphere coordinates.
# In a tall rectangle the sine approximation on the nearer half has relative
# error O(exp(-π*height)). Use the reciprocal shift at the remote edge.
function rectangle_root(rect,side,tile,x,y)
    near, far = tile+y,(rect.tiles-1-tile)+(1-y)
    remote = near>far
    height = rect.tileheight*min(near,far)
    direction = remote ? -side : side
    if rect.height>12
        b = π*height
        damping = exp(-2b)
        sine = complex((1+damping)*sinpi(x-0.5)/2,
                       direction*(-expm1(-2b))*cospi(x-0.5)/2)
        num,den = remote ? (1.,4exp(-π*rect.tileheight*near)*sine) : (sine,exp(-b))
    else
        T = 2rect.height
        seed = E.elliptic_constants(T)
        raw,swapped = E._elliptic_cell(complex(2x-1,2direction*height),T,seed)
        num,den = xor(remote,swapped) ? (1.,seed.k*raw) : (raw,1.)
    end
    slit_root((rect.beta-1)*den-num,rect.beta*den,side)
end

"""Parametric (z,R(z)) at (x,y) in the unit coordinates of one rectangular tile (zero-based)."""
function rectangle_point(f,side::Symbol,tile::Int,x::Real,y::Real)
    side in (:left,:right) || throw(ArgumentError("use :left or :right"))
    left = side==:left
    rect = left ? f.left : f.right
    0<=tile<rect.tiles && 0<=x<=1 && 0<=y<=1 || throw(ArgumentError("point outside rectangle"))
    direction = left ? 1 : -1
    u = rectangle_root(rect,direction,tile,x,y)
    z = left ? exterior(f.second,interior(f.first,u)) : interior(f.second,u)
    value = rectangle_value(rect,complex(x,direction*y*rect.tileheight),f.lambda)
    (; z,value)
end

function rectangle_value(rect,d,lambda)
    # F_L(v)=1/dn(Lv,k'), so only dn² on a single tile is required.
    T = rect.tileheight/2
    seed = E.elliptic_constants(T)
    raw,swapped = E._elliptic_cell(d,T,seed)
    num,den = swapped ? (1.,seed.k*raw) : (raw,1.)
    dn2 = (den-seed.k*num)*(den+seed.k*num)
    dn2/(dn2+lambda*den^2)
end

"""Physical intervals for targets (0,1,0) in the normalization at infinity."""
function band_endpoints(f)
    corner(side,count,x) = real(rectangle_point(f,side,count-1,x,1.).z)
    lefthand = real(rectangle_point(f,:left,0,1.,0.).z)
    righthand = real(rectangle_point(f,:right,0,1.,0.).z)
    ((lefthand, corner(:left,f.left.tiles,1.)),
     (corner(:left,f.left.tiles,0.),corner(:right,f.right.tiles,0.)),
     (corner(:right,f.right.tiles,1.),righthand))
end

"""Natural logarithms of the two physical transition-gap lengths, including subnormal gaps."""
function band_log_gaps(f)
    map(((f.left,f.first),(f.right,f.second))) do (rect,port)
        logkappa = rect.height>12 ? log(4.)-π*rect.height : log(E.elliptic_constants(2rect.height).k)
        kappa = exp(logkappa)
        function scaled_root(sign)
            t = rect.beta/((rect.beta-1)*kappa-sign)
            t/(1+sqrt(max(0.,(1-kappa*t)*(1+kappa*t))))
        end
        a,b = scaled_root(-1),scaled_root(1)
        u,v = kappa*a,kappa*b
        derivative = polynomial_secant(port.maps.inside,u,v)
        if port===f.first
            c = root_at(f.second,interior(port,u)-f.second.start)
            d = root_at(f.second,interior(port,v)-f.second.start)
            derivative *= divided(f.second,c,d)
        end
        logkappa+log(abs(port.span/4))+log(abs(a-b))+log(abs(derivative))
    end
end

# Find the root of smallest modulus. A generalized companion pencil permits
# tiny or zero highest coefficients without dividing by them.
function nearest_root(coeff)
    n = length(coeff)-1
    c = coeff ./ maximum(abs,coeff)
    A = zeros(ComplexF64,n,n)
    B = zeros(ComplexF64,n,n)
    for j in 1:n-1
        A[j,j+1] = B[j,j] = 1
    end
    A[n,:] .= .-c[1:n]
    B[n,n] = c[end]
    zs = filter(isfinite,eigvals(A,B))
    isempty(zs) && return complex(Inf)
    z = argmin(abs,zs)
    if abs(z)<=1.01
        # Polish the root, including roots near the disk centre.
        dc = (1:n).*c[2:end]
        for _ in 1:3
            derivative = evalpoly(z,dc)
            iszero(derivative) && break
            z -= evalpoly(z,c)/derivative
        end
    end
    z
end

function undo(port,z)
    if z!=port.start
        ratio = port.span/(z-port.start)
        if abs(ratio)<inv(8*(1+sum(abs,port.maps.inside)+sum(abs,port.maps.outside)))
            # Only the exterior can attain this value. Solve for 1/v directly,
            # including for very distant points where v would overflow.
            r = ratio/(2ratio-4)
            u = r
            for _ in 1:16
                prev = u
                u = r*(1+u^2*evalpoly(u,port.maps.outside))
                u==prev && break
            end
            return false,u
        end
    end
    target = 2-4*(z-port.start)/port.span
    coeff = port.maps.inside
    u = nearest_root([coeff[1]-target; coeff[2:end]])
    v = nearest_root([1.; -target; port.maps.outside])
    inside = abs(u)<=abs(v)
    root = inside ? u : v
    abs(root)<=1+1e-8 || error("unresolved seam; increase the Fourier order")
    inside, isreal(z) ? complex(real(root)) : root
end

function rectangle_inverse(rect,side,u)
    # 2βJ(u)-1 in homogeneous coordinates. Work from the nearer horizontal
    # edge, so a remote tile never requires subtracting two total heights.
    U = Complex{BigFloat}(u)
    a,b = -rect.beta*(1-U)^2-2U,2U
    if side==:right
        a,b = conj(a),conj(b)
    end
    tall = rect.height>12
    logk = tall ? log(big(4.))-big(π)*rect.height : log(BigFloat(E.elliptic_constants(2rect.height).k))
    remote = iszero(b) || log(abs(a))-log(abs(b)) > -logk/2
    s = if iszero(b)
        complex(zero(BigFloat))
    elseif remote
        exp(log(abs(b))-log(abs(a))-logk)*sign(b/a)
    else
        a/b
    end
    # Select the one-sided trace on the real cuts, including signed zeros.
    s = complex(real(s),remote ? -abs(imag(s)) : abs(imag(s)))
    if tall
        d = 0.5+asin(s)/big(π)
    else
        k = exp(logk)
        K = E._zolo_rf(big(0.),1-k^2,big(1.))
        d = (1+s*E._zolo_rf(1-s^2,1-(k*s)^2,one(s))/K)/2
    end
    (; chart=side, remote, coordinate=ComplexF64(side==:left ? d : conj(d)))
end

"""
    physical_point(f,z)

Return the chart address and R(z) for a finite input in the closed upper
half-plane. A rectangular address is in units of block width; if remote,
its origin is on the remote horizontal edge. Physical input precision
matters when adjacent bands are closer than a floating-point spacing.
"""
function physical_point(f,z::Number)
    isfinite(z) && imag(z)>=0 || throw(DomainError(z,"expected a finite point with Im(z) ≥ 0"))
    current = ComplexF64(z)
    isfinite(current) || throw(ArgumentError("the physical input exceeds the Float64 range"))
    value_at_input(y) = isreal(z) ? clamp(real(y),0.,1.) : y
    for (side,port,rect) in ((:right,f.second,f.right),(:left,f.first,f.left))
        inside,u = undo(port,current)
        if inside
            addr = rectangle_inverse(rect,side,u)
            return (; addr...,value=value_at_input(rectangle_value(rect,addr.coordinate,f.lambda)))
        end
        current -= shift(port,u)
    end
    w = f.k*acosh(complex(real(current),abs(imag(current))))
    q = exp(-2w)
    (; chart=:central,remote=false,coordinate=w,value=value_at_input(4q/(4q+f.lambda*(1+q)^2)))
end

end
