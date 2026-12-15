# For U'U = Ω, let r = ‖U*d‖, d = n + α/2 + t and t = Ω⁻¹ Im(v).
# Retain 0.08 of the Gaussian exponent to sum over all lattice points.
# Summing one shifted Gaussian at a time bounds this sum by the product
# of (1 + 1/(√0.08 Uᵢᵢ)). Another 0.02 absorbs the gradient's linear
# factor via max r exp(-0.02πr²) = 1/√(0.04πe).
function _riemann_radius2(U,t,direction=nothing)
    g = length(t)
    bound = zeros(g)
    logmass = 0.
    @inbounds for i in g:-1:1
        logmass += log1p(inv(sqrt(0.08)*U[i,i]))
        # Back substitution bounds |dᵢ| ≤ bound[i]*r.
        z = 1.
        for j in i+1:g
            z += abs(U[i,j])*bound[j]
        end
        bound[i] = z/U[i,i]
    end
    scale = 2π*maximum(bound)/sqrt(0.04π*exp(1.))
    multiplier = 2π*maximum(abs,t) + scale
    if !isnothing(direction)
        # At real arguments t = 0. For the m-th moments, the maximum
        # of r^m exp(-0.02πr²) is (m/(0.04πe))^(m/2).
        multiplier = max(multiplier,2scale^2,(sqrt(3.)*scale)^3*sum(abs,direction))
    end
    (40 + logmass + log(max(1.,multiplier)))/(0.9π)
end

# Fix coordinates from g down to 1. A whole subtree has the same ith
# frequency, so its contribution to gradient[i] uses just one product.
function _riemann_sum!(s,i,decay,phase,terms)
    cross = 0.
    @inbounds for j in i+1:length(s.d)
        cross += s.U[i,j]*s.d[j]
    end
    @inbounds begin
        u = s.U[i,i]
        center = -s.offset[i] - cross/u
        width = sqrt(s.radius2-decay)/u
        isfinite(width) && width <= max(2_000_000,s.maxterms) ||
            throw(ArgumentError("theta ellipsoid needs better conditioning"))
        value = moment = 0.0im
        lo,hi = ceil(Int,center-width),floor(Int,center+width)
        if i == 1
            terms += hi-lo+1
            terms <= s.maxterms ||
                throw(ArgumentError("theta ellipsoid exceeds maxterms=$(s.maxterms)"))
            for k in lo:hi
                x = k + s.half[1]
                exponent = decay + muladd(u,k+s.offset[1],cross)^2
                part = exp(-π*exponent)*cispi(muladd(x,s.phase[1],phase))
                value += part
                moment += x*part
            end
        else
            for k in lo:hi
                s.d[i] = k + s.offset[i]
                exponent = decay + muladd(u,s.d[i],cross)^2
                exponent <= s.radius2 || continue
                x = k + s.half[i]
                angle = muladd(x,s.phase[i],phase)
                part,terms = _riemann_sum!(s,i-1,exponent,angle,terms)
                value += part
                moment += x*part
            end
        end
        s.gradient[i] += moment
    end
    value,terms
end

function _riemann_factor(omega,v,c,maxterms)
    g = length(v)
    g > 0 && size(omega)==(g,g) && isreal(omega) && issymmetric(omega) && all(isfinite,omega) ||
        throw(ArgumentError("expected a finite symmetric real period matrix of size $g"))
    all(isfinite,v) || throw(ArgumentError("expected finite Jacobi coordinates"))
    length(c)==2 && all(col -> length(col)==g && all(x -> x==0 || x==1,col),c) ||
        throw(ArgumentError("expected two binary characteristics of length $g"))
    maxterms isa Integer && !(maxterms isa Bool) && maxterms>0 ||
        throw(ArgumentError("maxterms must be a positive integer"))
    F = cholesky!(Symmetric(Matrix{Float64}(omega)); check=false)
    issuccess(F) || throw(ArgumentError("omega must be positive definite"))
    F
end

"""
    _riemann_theta(omega, v, c; maxterms=2_000_000)

Sum theta with binary characteristic `c = (α,β)` and period matrix
`im * omega`. The value and holomorphic gradient both carry the same
positive factor exp(-π Im(v)ᵀ Ω⁻¹ Im(v)). The gradient does not
differentiate this factor. `terms` counts retained lattice points.
"""
function _riemann_theta(omega::AbstractMatrix,v::AbstractVector,c; maxterms=2_000_000)
    F = _riemann_factor(omega,v,c,maxterms)
    g = length(v)
    t = ldiv!(F,Float64.(imag.(v)))
    radius2 = _riemann_radius2(F.U,t)
    half,offset,phase,q = zeros(g),zeros(g),zeros(g),zeros(g)
    a,b = c
    angle = 0.
    # Reduce both periods. In the new sum x = n + α/2 + q, hence the
    # original frequency in the holomorphic derivative is x - q.
    for i in 1:g
        w = Float64(real(v[i]))
        p,q[i] = round(w),round(t[i])
        r = w-p
        half[i] = a[i]/2
        offset[i] = (t[i]-q[i])+half[i]
        phase[i] = 2r+b[i]
        angle += a[i]*rem(p,2) - b[i]*rem(q[i],2) - 2r*q[i]
    end
    gradient = zeros(ComplexF64,g)
    s = (; U=F.U,d=zeros(g),offset,half,phase,gradient,radius2,maxterms)
    value,terms = _riemann_sum!(s,g,0.,0.,0)
    factor = cispi(angle)
    @inbounds for i in 1:g
        gradient[i] = (2π*im*factor)*(gradient[i]-q[i]*value)
    end
    (; value=factor*value,gradient,terms)
end

# A real argument pairs x with -x. Keep the representative whose last
# nonzero coordinate is positive, counting both toward the work limit.
# Each subtree returns sums of cos, sin and (t⋅x)sin with Gaussian weights.
# Its outer coordinates are fixed, so the two weighted outer products
# can be accumulated one column at a time after the inner sums.
function _riemann_moment_sum!(s,i,decay,angle,projection,paired,terms)
    g = length(s.x)
    cross = 0.
    @inbounds for j in i+1:g
        cross += s.U[i,j]*s.x[j]
    end
    @inbounds begin
        u = s.U[i,i]
        center = -s.half[i] - cross/u
        width = sqrt(s.radius2-decay)/u
        isfinite(width) && width <= max(2_000_000,s.maxterms) ||
            throw(ArgumentError("theta ellipsoid needs better conditioning"))
        lo = paired ? ceil(Int,center-width) : 0
        hi = floor(Int,center+width)
        value = sine = directional = 0.
        first = h = hdiag = d = ddiag = 0.
        for k in lo:hi
            x = k+s.half[i]
            exponent = decay + muladd(u,x,cross)^2
            exponent <= s.radius2 || continue
            phase = muladd(x,s.phase[i],angle)
            along = muladd(x,s.t[i],projection)
            pair = paired || !iszero(x)
            if i == 1
                multiplicity = pair ? 2 : 1
                terms += multiplicity
                terms <= s.maxterms ||
                    throw(ArgumentError("theta ellipsoid exceeds maxterms=$(s.maxterms)"))
                sn,cs = sincospi(phase)
                weight = multiplicity*exp(-π*exponent)
                cv,sv = weight*cs,weight*sn
                dv = sv*along
            else
                s.x[i] = x
                cv,sv,dv,terms = _riemann_moment_sum!(s,i-1,exponent,phase,along,pair,terms)
            end
            value += cv
            sine += sv
            directional += dv
            first += x*sv
            h += x*cv
            d += x*dv
            hdiag += x^2*cv
            ddiag += x^2*dv
        end
        s.gradient[i] += first
        s.hessian[i,i] += hdiag
        s.third[i,i] += ddiag
        for j in i+1:g
            s.hessian[j,i] += h*s.x[j]
            s.third[j,i] += d*s.x[j]
        end
    end
    value,sine,directional,terms
end

"""
    _riemann_moments(omega, v, c, t; maxterms=2_000_000)

Real theta value, gradient, Hessian and directional derivative of the
Hessian along `t`, all evaluated at the real argument `v` and period
matrix `im * omega` with binary characteristic `c`.
"""
function _riemann_moments(omega::AbstractMatrix,v::AbstractVector,c,t::AbstractVector;
                          maxterms=2_000_000)
    F = _riemann_factor(omega,v,c,maxterms)
    g = length(v)
    isreal(v) && length(t)==g && isreal(t) && all(isfinite,t) ||
        throw(ArgumentError("expected a real argument and a finite real direction of length $g"))
    direction = Vector{Float64}(t)
    x,half,phase = zeros(g),zeros(g),zeros(g)
    radius2 = _riemann_radius2(F.U,x,direction)
    a,b = c
    factor = 1.
    for i in 1:g
        w = Float64(real(v[i]))
        p = round(w)
        half[i] = a[i]/2
        phase[i] = 2(w-p)+b[i]
        a[i]==1 && !iszero(rem(p,2)) && (factor = -factor)
    end
    gradient,hessian,third = zeros(g),zeros(g,g),zeros(g,g)
    s = (; U=F.U,x,half,phase,t=direction,gradient,hessian,third,radius2,maxterms)
    value = factor*first(_riemann_moment_sum!(s,g,0.,0.,0.,false,0))
    @inbounds for i in 1:g
        gradient[i] *= -2π*factor
        for j in i:g
            hessian[i,j] = hessian[j,i] = -(2π)^2*factor*hessian[j,i]
            third[i,j] = third[j,i] = (2π)^3*factor*third[j,i]
        end
    end
    (; value,gradient,hessian,third)
end
