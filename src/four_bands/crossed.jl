"""Two sheets with a shared left slit. H contains the four positive wall lengths."""
struct CrossedGeometry
    e::Vector{Float64}
    p::Vector{Float64}
    mom::Matrix{Float64}
    H::Vector{Float64}
    critical::ComplexF64
    order::Int
end

struct CrossedFourBands
    geom::CrossedGeometry
    endpoints::Vector{Float64}
    n::Int
    n1::Int
    n2::Int
    T::Float64
    h::Float64
    levels::NTuple{2,Float64}
    diagnostics::NamedTuple
end

source_genus(::CrossedFourBands) = 3
_wall_target(::CrossedFourBands,b) = isodd(b) ? 1 : -1
_shift(f::CrossedFourBands) = round(Int,f.levels[1]-f.levels[2])
_plot_counts(f::CrossedFourBands) = (f.n1,f.n1-_shift(f),f.n2,f.n2+_shift(f))
_cross_origin(g) = complex(-1.0,g.H[1])
_theta_map(g::CrossedGeometry) = (_cross_origin(g),(-1,1,-1))
_cross_tip(g) = _upper_coordinate(g,g.critical,_cross_origin(g))
period_parameters(f::CrossedFourBands) = (; tau=im*f.T, omega=ThetaCurve(f.geom).omega,
    n=f.n, n1=f.n1, n2=f.n2, levels=f.levels, h=f.h)

# U(e₁)=1, and the successive horizontal displacements are -2, +2, -2, +2.
# For Y=∏√(z-eⱼ) the signs of Y on gaps 2,4,6 are -, +, -.
# The unique ramification point over the slit tip lies inside H.
function _cross_geometry(ends,order)
    e = Float64.(collect(ends))
    _check_endpoints(e)
    M = Matrix{Float64}(undef,7,3)
    for i in 1:7
        M[i,:] = moments(e,i,order)
    end
    p = M[[2,4,6],:] \ fill(2.0,3)
    d = muladd(4p[1],p[3],-p[2]^2)
    d > 0 && p[3] > 0 || throw(GeometryError("crossed slits require an interior branch point"))
    λ = complex(-p[2],sqrt(d))/(2p[3])
    H = M[1:2:7,:]*p
    all(t->isfinite(t) && t>0,H) || throw(GeometryError("unresolved crossed wall lengths"))
    CrossedGeometry(e,p,M,H,λ,order)
end

function _cross_inputs(n1,n2,T,h,levels,order)
    all(k->k isa Integer && !(k isa Bool) && 0<k<2^53,(n1,n2)) && Int(n1)+Int(n2)<2^53 ||
        throw(ArgumentError("N1 and N2 must be positive integers with sum below 2^53"))
    !(T isa Bool || h isa Bool) && 0<Float64(T) && isfinite(Float64(T)*(n1+n2)) && -1<Float64(h)<1 ||
        throw(ArgumentError("expected T > 0 and slit tip -1 < H < 1"))
    order isa Int && order>=2 || throw(ArgumentError("quadrature order must be at least two"))
    length(levels)==2 && all(t->t isa Real && !(t isa Bool) && isfinite(t),levels) ||
        throw(ArgumentError("expected two finite slit levels"))
    a,b = Float64.(levels)
    0<a<n1 && 0<b<n2 || throw(ArgumentError("each slit level must lie strictly between 0 and its tile count"))
    δ = round(Int,a-b)
    abs(a-b-δ) <= min(1e-8,16eps(max(a,b,1.0))) && -n2<δ<n1 ||
        throw(ArgumentError("the two slit levels must differ by an integer number of tiles"))
    δ
end

# The two domains meet at height a*T. R₂ is translated by i*(a-b)*T.
function _restore_crossed(e,E,n1,n2,T,h,levels,order)
    δ = _cross_inputs(n1,n2,T,h,levels,order)
    g = _cross_geometry(e,order)
    ends = Float64.(collect(E))
    _check_endpoints(ends)
    for j in 1:2:7
        g.e[j] <= ends[j] < ends[j+1] <= g.e[j+1] ||
            throw(GeometryError("working interval outside the crossed wall"))
    end
    target = [n1,n1-δ,n2,n2+δ]
    fine = _cross_geometry(e,2order)
    height_error = maximum(maximum(abs,g0.H/T-target) for g0 in (g,fine))
    height_error <= 1e-7 || throw(GeometryError("crossed height error $height_error tiles at doubled order"))
    err = maximum(abs(_cross_tip(g0)-complex(h,T*levels[1])) for g0 in (g,fine))
    err <= 1e-8*min(1.0,T) || throw(GeometryError("crossed slit tip error $err at doubled order"))
    diagnostics = (; max_height_error_tiles=height_error, slit_error=err, counts=Tuple(target))
    CrossedFourBands(g,ends,n1+n2,n1,n2,T,h,Tuple(levels),diagnostics)
end

# Logarithmic cross ratios for the six interior corners. Translation of all
# six coordinates is a real Möbius transformation. Choose e₄ = -e₅.
function _cross_points(v)
    u = [0.; cumsum(exp.(v))]
    u .-= (u[3]+u[4])/2
    [-1.; tanh.(u./2); 1.]
end

# Equal rectangles admit a direct inverse: send the tip q to 0 in the disk
# and take both square roots of each of the four corner images in cyclic order.
function _equal_cross_seed(height,h,fraction)
    q = elliptic_value(complex(h,height*fraction),height)
    k = elliptic_constants(height).k
    corners = (1.,inv(k),-inv(k),-1.)
    β = [angle((w-q)/(w-conj(q))) for w in corners]
    α = [0.; cumsum(mod.(diff(β),2π)) ./ 2]
    append!(α,α .+ π)
    u = [log(sin(t/2)/sin((α[8]-t)/2)) for t in α[2:7]]
    all(>(0),diff(u)) || throw(GeometryError("unresolved elliptic corner images"))
    log.(diff(u))
end

function _cross_fit(v,order,heights,tip)
    function at(w)
        g = _cross_geometry(_cross_points(w),order)
        dz = _cross_tip(g)-tip
        [log.(g.H[1:3]./heights); real(dz); imag(dz)/heights[1]]
    end
    r = at(v)
    for iter in 1:40
        norm(r,Inf)<2e-11 && return v
        J = zeros(5,5)
        for k in 1:5
            d = zeros(5)
            d[k] = 1e-5
            J[:,k] = (at(v+d)-at(v-d))/(2d[k])
        end
        step = J \ r
        norm(step,Inf)>1 && (step ./= norm(step,Inf))
        accepted = false
        for j in 0:14
            trial = v - exp2(-j)*step
            try
                rr = at(trial)
                if norm(rr)<norm(r)
                    v,r = trial,rr
                    accepted = true
                    break
                end
            catch err
                _recoverable(err) || rethrow()
            end
        end
        accepted || break
    end
    norm(r,Inf) < 1e-9 && return v
    throw(GeometryError("crossed rectangle solve stalled at residual $(norm(r,Inf))"))
end

"""
    crossed_fourbands(n1, n2, T, h; levels=(min(n1,n2)/2, min(n1,n2)/2), order=128)

Glue the opposite banks of the left slits [-1,h]+im*T*levels[j].
The slit levels may be fractional with integer difference. Return the degree
n1+n2 filter with targets (+1,-1,+1,-1) and its four maximal intervals.
"""
function crossed_fourbands(n1::Integer,n2::Integer,T::Real,h::Real;
                           levels=(min(n1,n2)/2,min(n1,n2)/2),order::Int=128)
    δ = _cross_inputs(n1,n2,T,h,levels,order)
    n1,n2,T,h = Int(n1),Int(n2),Float64(T),Float64(h)
    a,b = Float64.(levels)
    heights = T .* [n1,n1-δ,n2]
    tip = complex(h,T*a)
    H = (n1+n2)*T/2
    fraction = (a/n1+b/n2)/2
    seed = _equal_cross_seed(H,h,fraction)
    v = try
        _cross_fit(seed,order,heights,tip)
    catch ex
        _recoverable(ex) || rethrow()
        # Continuous deformation from the double cover. The intermediate
        # rectangles need not have integer heights in tile units.
        w = seed
        for t in 0.125:0.125:1
            w = _cross_fit(w,order,(1-t)*H .+ t.*heights,complex(h,(1-t)*H*fraction+t*T*a))
        end
        w
    end
    e = _cross_points(v)
    _restore_crossed(e,e,n1,n2,T,h,(a,b),order)
end

function height_tiles(f::CrossedFourBands,x::Real,band::Integer)
    g,i = f.geom,2band-1
    a,b = g.e[i:i+1]
    a<=x<=b || throw(ArgumentError("point outside crossed wall $band"))
    δ = _shift(f)
    start = (0,f.n1,δ,f.n2+δ)[band]
    step = _wall_target(f,band)
    x==a && return Float64(start)
    x==b && return Float64(start+step*_plot_counts(f)[band])
    start + step*dot(g.p,moments(g.e,i,g.order,_angle(a,b,x),π))/f.T
end

function _gap_level(f::CrossedFourBands,x)
    e,δ = f.geom.e,_shift(f)
    x<e[1] || x>e[8] ? 0 : x<e[3] ? f.n1 : x<e[5] ? δ : f.n2+δ
end

function sc_coordinate(f::CrossedFourBands,z::Number)
    isfinite(z) || throw(ArgumentError("finite argument required"))
    g = f.geom
    imag(z)>0 && return _upper_coordinate(g,ComplexF64(z),_cross_origin(g))
    imag(z)<0 && return conj(sc_coordinate(f,conj(z)))
    x = Float64(real(z))
    i = searchsortedlast(g.e,x)
    if i==0 || x>last(g.e)
        return complex(_outer_abscissa(g,x,-1),0.)
    end
    if isodd(i) || g.e[i]==x
        band = (i+1)÷2
        return complex(_wall_target(f,band),f.T*height_tiles(f,x,band))
    end
    inc = dot(g.p,moments(g.e,i,g.order,_angle(g.e[i],g.e[i+1],x),π))
    complex((i==4 ? -1 : 1)*(1-inc),_gap_level(f,x)*f.T)
end
