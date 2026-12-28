# Curvature -1 volume of one labelled chamber, equal to Catalan's constant.
const ENTROPY_VOLUME = 0.91596559417721901505
# (3/16) Γ(2/3)^5 / Γ(1/3)
const _ENTROPY_COEFFICIENT = 0.31865517888846795

# Positive half of the 12-point Gauss–Legendre rule on [-1,1].
const _HEX_GL12 = (
    (0.1252334085114689, 0.2491470458134028),
    (0.3678314989981802, 0.2334925365383548),
    (0.5873179542866175, 0.2031674267230659),
    (0.7699026741943047, 0.1600783285433462),
    (0.9041172563704749, 0.1069393259953184),
    (0.9815606342467192, 0.0471753363865118),
)

@inline _hex_logadd(x,y) = max(x,y) + log1p(exp(-abs(x-y)))

# Sorting network keeps the four breakpoints in a tuple, without allocation.
@inline function _hex_sort4(values)
    a,b,c,d = values
    a,b = minmax(a,b)
    c,d = minmax(c,d)
    a,c = minmax(a,c)
    b,d = minmax(b,d)
    b,c = minmax(b,c)
    (a,b,c,d)
end

@inline function _hex_profile(v, r)
    a,b,c,d = r
    # Subtract the maximum of the piecewise-linear part in log coordinates.
    s = max(a-v,0.) + max(b-v,0.) + max(v-c,0.) + max(v-d,0.)
    h = (1+exp(-abs(v-a))) * (1+exp(-abs(v-b))) *
        (1+exp(-abs(v-c))) * (1+exp(-abs(v-d)))
    exp(-s/3)/cbrt(h)
end

# Integrate from a breakpoint toward a neighbouring one, no further than 30.
function _hex_side(r, v, direction, width)
    integral = 0.
    left = 0.
    for stop in (4.,12.,30.)
        right = min(width,stop)
        half = 0.5*(right-left)
        mid = v + direction*(left+half)
        value = 0.
        for (x,w) in _HEX_GL12
            value += w*(_hex_profile(mid-x*half,r) + _hex_profile(mid+x*half,r))
        end
        integral += half*value
        width <= right && break
        left = right
    end
    integral
end

# The four arguments are logarithms. A large middle gap gives a long flat
# section, whose area must be included even when exp(-gap) underflows.
function _hex_logperiod(base, r)
    a,b,c,d = r
    # Centre at the plateau, avoiding loss of accuracy when all r are large.
    r = (a-b,0.,c-b,d-b)
    a,b,c,d = r
    value = _hex_side(r,a,-1.,30.) + _hex_side(r,d,1.,30.)
    value += 1.5*(exp((a-b-60)/3) + exp((c-d-60)/3))
    for k in 1:3
        lo,hi = r[k],r[k+1]
        gap = hi-lo
        gap > 0 || continue
        width = min(gap/2,30.)
        value += _hex_side(r,lo,1.,width) + _hex_side(r,hi,-1.,width)
        if gap > 60
            # At distance ≥30 from all transitions the smooth correction
            # differs from 1 by at most (4/3)exp(-30).
            value += k==2 ? gap-60 : 3*exp(-10)*(-expm1(-(gap-60)/3))
        end
    end
    log(value) + base/3
end

@inline function _hex_finite_period(d, i, j, k, l)
    r = (0.,d[i+1][j]-d[i][j],d[i+1][k]-d[i][k],d[i+1][l]-d[i][l])
    r = _hex_sort4(r)
    _,_,c,e = r
    base = d[i][i+1] - d[i][j] - d[i][k] - d[i][l] - c - e
    _hex_logperiod(base,r)
end

@inline function _hex_infinite_period(d, i, j, k, l, m)
    r = (-d[i][j],-d[i][k],-d[i][l],-d[i][m])
    r = _hex_sort4(r)
    a,b,_,_ = r
    _hex_logperiod(a+b,r)
end

function _hex_logarea(d)
    l1 = _hex_finite_period(d,1,3,4,5)
    l2 = _hex_finite_period(d,2,1,4,5)
    l3 = _hex_finite_period(d,3,1,2,5)
    l4 = _hex_finite_period(d,4,1,2,3)
    l5 = _hex_infinite_period(d,5,1,2,3,4)
    l6 = _hex_infinite_period(d,1,2,3,4,5)
    # Triangulation using sides 1+2, 3+4, 5+6 as the central triangle.
    # All summands are positive even next to an ideal vertex.
    terms = (l1+l2,l3+l4,l5+l6,l1+l3,l2+l3,l2+l4)
    scale = maximum(terms)
    scale + log((sqrt(3.)/4)*sum(t -> exp(t-scale),terms))
end

"""
    entropy_density(logs) -> Float64

Hyperbolic volume density for six cyclically ordered marked points with
the sixth at infinity. Pass four natural logarithms of successive gaps.
Hold one log gap fixed and integrate against the other three. This is
unnormalized volume, so summing the four sectors with largest gap 1 gives
`ENTROPY_VOLUME`. See docs/volumes-entropy.md for the entropy convention.
"""
function entropy_density(logs)::Float64
    length(logs)==4 || throw(ArgumentError("expected four log gaps"))
    u,v,w,t = Float64.(Tuple(logs))
    all(isfinite, (u,v,w,t)) || throw(ArgumentError("log gaps must be finite"))
    uv = _hex_logadd(u,v)
    vw = _hex_logadd(v,w)
    wt = _hex_logadd(w,t)
    uvw = _hex_logadd(uv,w)
    vwt = _hex_logadd(v,wt)
    uvwt = _hex_logadd(uv,wt)
    d = ((0.,u,uv,uvw,uvwt), (u,0.,v,vw,vwt), (uv,v,0.,w,wt),
         (uvw,vw,w,0.,t), (uvwt,vwt,wt,t,0.))
    # Includes the fixed gap (the scale Jacobian) and the three log factors.
    weight = (u+v+w+t - 2*(uv+vw+wt+uvw+vwt+uvwt))/3
    _ENTROPY_COEFFICIENT * exp(weight - 2*_hex_logarea(d))
end
