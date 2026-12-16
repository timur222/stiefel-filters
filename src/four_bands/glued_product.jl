# r(x) = factor * 2^exponent * ∏(x-z) / ∏(x-p). Keeping the binary
# exponent separate also permits a prefactor outside the Float64 range.
struct _GlueProduct
    zeros::Vector{ComplexF64}
    poles::Vector{ComplexF64}
    factor::Float64
    exponent::Int
    pairscale::Float64
end

_glue_scale(z::ComplexF64,k) = complex(ldexp(real(z),k),ldexp(imag(z),k))
_glue_scale(x::Float64,k) = ldexp(x,k)
_glue_exp(z) = exponent(max(abs(real(z)),abs(imag(z))))

function _glue_factors(roots,x,denominator)
    m,e = 1.0+0im,0
    for r in roots
        d = x-r
        # Compare each component separately. A very close conjugate
        # pair off the real axis must not remove a real plot sample.
        if denominator && abs(real(d)) <= 4eps(Float64)*abs(real(r)) &&
                          abs(imag(d)) <= 4eps(Float64)*abs(imag(r))
            throw(DomainError(x,"direct pole or unresolved pole position"))
        end
        iszero(d) && return 0.0im,0
        if !isfinite(d)  # Difference of finite numbers of opposite sign.
            d = x/2-r/2
            e += 1
        end
        k = _glue_exp(d)
        m *= _glue_scale(d,-k)
        j = _glue_exp(m)
        m = _glue_scale(m,-j)
        e += k+j
    end
    m,e
end

function _glue_product(z,p,x0::Real,r0::Real,c)
    x,r = ComplexF64(x0),Float64(r0)
    isfinite(x) && isfinite(r) && !iszero(r) ||
        throw(ArgumentError("expected finite normalization point and nonzero finite value"))
    # A point at infinity contributes no affine factor.
    roots(v) = ComplexF64[t for t in v if !isinf(t)]
    Z,P = roots(z),roots(p)
    all(isfinite,Z) && all(isfinite,P) || throw(ArgumentError("invalid root or pole"))
    a,i = _glue_factors(Z,x,false)
    b,j = _glue_factors(P,x,true)
    iszero(a) && throw(DomainError(x0,"normalization point is a zero"))
    m,k = frexp(r)
    f = m*(b/a)
    abs(imag(f)) <= 1e-9*abs(f) || throw(ArgumentError("expected conjugate roots and poles"))
    # (1-μ)(1+μ), avoiding cancellation when μ is close to one.
    _GlueProduct(Z,P,real(f),k+j-i,c.scale*(2/(1+c.k)))
end

function _glue_eval(f::_GlueProduct,x::Number)
    w = ComplexF64(x)
    isfinite(w) || throw(ArgumentError("finite argument required"))
    b,j = _glue_factors(f.poles,w,true)
    a,i = _glue_factors(f.zeros,w,false)
    q = f.factor*(a/b)
    m = isreal(w) ? real(q) : q
    iszero(m) && return (;direct=m,reciprocal=Inf,method=:theta)
    e = f.exponent+i-j
    direct = _glue_scale(m,e)
    h,k = frexp(f.pairscale)
    reciprocal = _glue_scale(h/m,k-e)
    isfinite(direct) && isfinite(reciprocal) ||
        throw(DomainError(x,"unresolved pole or overflow in rational product"))
    (;direct,reciprocal,method=:theta)
end
