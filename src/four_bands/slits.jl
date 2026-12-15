# A pair of monotone boundary traces of log Y: each runs from -1 to
# 1+iH. On the first trace arg Y=0, on the second arg Y=π. At a slit
# mouth the end of one vertical segment and the start of the next are
# distinct prime ends, separated by the two banks.
struct _TracePanel
    a::Float64
    b::Float64
    coefficients::Vector{Float64}
end

struct _SlitArc
    start::ComplexF64
    stop::ComplexF64
    bank::Int
    low::Float64
    high::Float64
    panels::Vector{_TracePanel}
end

"""Degree n filter on a slit rectangle with elliptic theta layer potentials."""
struct SlitFilter
    n::Int
    T::Float64
    left::Vector{Tuple{Int,Float64}}
    right::Vector{Tuple{Int,Float64}}
    order::Int
    layers::Vector{_SlitLayer}
    offset::Float64
    positive::Vector{_SlitArc}
    negative::Vector{_SlitArc}
    walls::Vector{_SlitArc}
    endpoints::Vector{Float64}
    diagnostics::NamedTuple
end

source_genus(f::SlitFilter) = 1+length(f.layers)
_wall_target(f::SlitFilter,j) = j<=length(f.left)+1 ? -1 : 1
_plot_counts(f::SlitFilter) = [round(Int,imag(a.stop-a.start)/f.T) for a in f.walls]

function _slit_data(n,side)
    result = Tuple{Int,Float64}[]
    for pair in side
        (pair isa Tuple || pair isa Pair || pair isa AbstractVector) && length(pair)==2 ||
            throw(ArgumentError("each slit needs (integer level, depth)"))
        level,depth = pair
        level isa Integer && !(level isa Bool) && 0<level<n ||
            throw(ArgumentError("slit levels must be integers strictly between zero and N"))
        depth isa Real && !(depth isa Bool) && 0<Float64(depth)<2 ||
            throw(ArgumentError("slit depth is a length in (0,2)"))
        push!(result,(level,depth))
    end
    sort!(result)
    all(>(0),diff(first.(result))) || throw(ArgumentError("repeated level on the same side"))
    result
end

# The square parameter at a slit tip removes the square-root singularity.
function _trace_point(arc,t)
    t==0 && return arc.start
    t==1 && return arc.stop
    u = arc.bank<0 ? t*(2-t) : arc.bank>0 ? t^2 : t
    arc.start + u*(arc.stop-arc.start)
end

# Tabulate the regular part of log|Y|, including on the two banks. Analytic
# endpoint logarithms are added back at lookup. The interpolants make a
# dense plot inexpensive without re-summing the layers on every bisection.
function _trace_series!(panels,at,a,b,tol,depth)
    n = 24
    f = [at(a+(b-a)*cospi((k-.5)/(2n))^2) for k in 1:n]
    all(isfinite,f) || throw(GeometryError("nonfinite slit boundary trace"))
    c = [2/n*sum(f[k]*cospi(j*(k-.5)/n) for k in 1:n) for j in 0:n-1]
    c[1] /= 2
    tail = sum(abs,@view c[end-4:end])
    if tail > tol && depth>0
        mid = (a+b)/2
        e1 = _trace_series!(panels,at,a,mid,tol,depth-1)
        e2 = _trace_series!(panels,at,mid,b,tol,depth-1)
        return max(e1,e2)
    end
    push!(panels,_TracePanel(a,b,c))
    tail
end

function _trace_value(arc,t)
    t<=0 && return arc.low
    t>=1 && return arc.high
    p = first(arc.panels)
    for panel in arc.panels
        p = panel
        t<=p.b && break
    end
    u = 2*(t-p.a)/(p.b-p.a)-1
    v,w = 0.,0.
    @inbounds for k in length(p.coefficients):-1:2
        v,w = muladd(2u,v,p.coefficients[k]-w),v
    end
    value = muladd(u,v,p.coefficients[1]-w)
    isinf(arc.low) && (value+=2log(t))
    isinf(arc.high) && (value-=2log1p(-t))
    value
end

function _trace_inverse(arc,value)
    value<=arc.low && return arc.start
    value>=arc.high && return arc.stop
    a,b = 0.,1.
    for _ in 1:52
        t = (a+b)/2
        if _trace_value(arc,t)<value
            a=t
        else
            b=t
        end
    end
    _trace_point(arc,(a+b)/2)
end

function _trace_chain(side,cuts,H,layers,offset)
    arcs = _SlitArc[]
    err = 0.
    function record(a,b,bank)
        # On a vertical arc the value at its initial mouth belongs to
        # the bank with positive vertical displacement, and conversely.
        lo = real(_strip_log(a,H,layers,bank==0 ? 1 : bank))-offset
        hi = real(_strip_log(b,H,layers,bank==0 ? -1 : bank))-offset
        lo < hi || throw(GeometryError("unresolved slit arc near $a, $b at order $(isempty(layers) ? 0 : length(layers[1].coeffs))"))
        arc = _SlitArc(a,b,bank,lo,hi,_TracePanel[])
        function regular(t)
            v = real(_strip_log(_trace_point(arc,t),H,layers,bank))-offset
            isinf(lo) && (v-=2log(t))
            isinf(hi) && (v+=2log1p(-t))
            v
        end
        err = max(err,_trace_series!(arc.panels,regular,0.,1.,3e-11,12))
        push!(arcs,arc)
    end
    if side==1
        record(-1.0+0im,1.0+0im,0)
    end
    start = complex(Float64(side),0.)
    for c in cuts
        c.side==side || continue
        mouth = complex(Float64(side),c.y)
        tip = mouth+c.d
        record(start,mouth,0)
        record(mouth,tip,-1)
        record(tip,mouth,1)
        start = mouth
    end
    record(start,complex(Float64(side),H),0)
    if side==-1
        record(complex(-1.,H),complex(1.,H),0)
    end
    arcs,err
end

# Y=e^L, x=Y/(Y+2|Y(-1+iH)|). The normalized real logarithm is
# log|x/(1-x)|. Its sign branch is negative on the left and top.
_slit_x(t,sign) = sign==1 ? inv(1+exp(-t)) : -inv(expm1(-t))

function _slit_parameters(n,tau,left,right)
    1<=n<2^53 && !(n isa Bool) || throw(ArgumentError("expected positive integer degree below 2^53"))
    T = _period_tau(tau)
    n = Int(n)
    H = n*T
    isfinite(H) || throw(ArgumentError("rectangle height must be finite"))
    L,R = _slit_data(n,left),_slit_data(n,right)
    lengths = Dict(L)
    for (j,d) in R
        get(lengths,j,0.)+d<2 || throw(ArgumentError("opposing slits at level $j touch or overlap"))
    end
    n,T,H,L,R
end

"""
    slit_filter(n, T; left=[], right=[], order=nothing)

The rectangle has width 2 and height n*T. Each (level, depth) cuts a
horizontal segment of the specified length at height level*T. T can be
positive real or the purely imaginary period iT. The map uses Jacobi theta
functions and order odd Chebyshev modes per slit. With order omitted, try
32, 64 and 128 modes as needed. The left bands come first.
"""
function slit_filter(n::Integer,tau;left=(),right=(),order=nothing)
    n,T,H,L,R = _slit_parameters(n,tau,left,right)
    isnothing(order) || (order isa Int && order>=2) ||
        throw(ArgumentError("at least two odd modes per slit required"))
    cuts = [_Slit(s,j,j*T,-s*d) for (s,list) in ((-1,L),(1,R)) for (j,d) in list]
    p = something(order,32)
    layers,err = _slit_layers(cuts,H,p)
    while isnothing(order) && err>1e-10 && p<128
        p *= 2
        layers,err = _slit_layers(cuts,H,p)
    end
    err<=1e-8 || throw(GeometryError("slit boundary residual $err at order $p, increase --order"))
    offset = log(2.)+real(_strip_log(complex(-1.,H),H,layers))
    neg,en = _trace_chain(-1,cuts,H,layers,offset)
    pos,ep = _trace_chain(1,cuts,H,layers,offset)
    max(en,ep)<=1e-8 || throw(GeometryError("insufficient resolution of slit boundary traces"))
    walls = [reverse(neg[1:3:end-1]);pos[2:3:end]]
    E = Float64[]
    for (j,wall) in enumerate(walls)
        if j<=length(L)+1
            push!(E,_slit_x(wall.high,-1),_slit_x(wall.low,-1))
        else
            push!(E,_slit_x(wall.low,1),_slit_x(wall.high,1))
        end
    end
    E[1],E[2length(L)+2],E[end] = -1.,0.,1.
    all(isfinite,E) && all(>(0),diff(E)) ||
        throw(GeometryError("slit endpoints coalesce at Float64 precision"))
    info = (;slit_residual=err,trace_tail=max(en,ep),unknowns=length(cuts)*p)
    SlitFilter(n,T,L,R,p,layers,offset,pos,neg,walls,E,info)
end

function _trace_at(arcs,t)
    for arc in arcs
        t<=arc.high && return _trace_inverse(arc,t)
    end
    last(arcs).stop
end

_slit_real_log(x) = log(abs(x))-log(abs(1-x))

function height_tiles(f::SlitFilter,x::Real,j::Integer)
    1<=j<=length(f.walls) || throw(ArgumentError("invalid band number"))
    a,b = f.endpoints[2j-1:2j]
    a<=x<=b || throw(ArgumentError("point outside slit band $j"))
    arc = f.walls[j]
    if x==a || x==b
        lastend = (x==b)==(_wall_target(f,j)>0)
        return round(imag(lastend ? arc.stop : arc.start)/f.T)
    end
    imag(_trace_inverse(arc,_slit_real_log(Float64(x))))/f.T
end

function wall_values(f::SlitFilter,x::Real,j::Integer)
    _wall_values_at(height_tiles(f,x,j),f.T,_wall_target(f,j))
end

"""
    slit_projection(f, w; bank=:above, method=:green)

Map a point of the closed slit rectangle to the normalized upper half-plane.
At a slit, select the limit from increasing (:above) or decreasing (:below)
imaginary parts. The two values agree at the tip. Use method=:riemann for
genus-g theta inversion, or reuse riemann_surface(f) for many evaluations.
"""
function slit_projection(f::SlitFilter,w::Number;bank=:above,method=:green)
    method==:riemann && return riemann_projection(riemann_surface(f),w;bank)
    method==:green || throw(ArgumentError("choose :green or :riemann"))
    H = f.n*f.T
    bank in (:above,:below) || throw(ArgumentError("choose :above or :below"))
    -1<=real(w)<=1 && 0<=imag(w)<=H || throw(ArgumentError("point outside rectangle"))
    z = ComplexF64(w)
    z==-1 && return 0.
    z==complex(1.,H) && return 1.
    z==complex(-1.,H) && return -1.
    t = _strip_log(z,H,f.layers,bank==:above ? 1 : -1)-f.offset
    if abs(real(z))==1 || imag(z)==0 || imag(z)==H ||
       any(l->imag(z)==l.cut.y && 0<=(real(z)-l.cut.side)/l.cut.d<=1,f.layers)
        return _slit_x(real(t),cos(imag(t))<0 ? -1 : 1)
    end
    real(t)<0 ? exp(t)/(1+exp(t)) : inv(1+exp(-t))
end

# Poisson integral on 0 < Im log(x/(1-x)) < π. The substitution
# t = ξ + log(sin u/sin(L-u)) changes each Poisson measure to du/π.
# Split at corners, then remove endpoint square roots with a cosine rule.
function _trace_poisson(arcs,ξ,φ)
    L = π-φ
    L<=0 && return 0.0im
    s,c = sincos(φ)
    value = 0.0im
    a = 0.
    for arc in arcs
        b = isinf(arc.high) ? L : clamp(atan(s,exp(ξ-arc.high)-c),a,L)
        if b>a
            value += _quad(0.,1.,3e-11) do v
                u = a+(b-a)*sinpi(v/2)^2
                t = u<=0 ? -Inf : u>=L ? Inf : ξ+log(sin(u)/sin(L-u))
                _trace_inverse(arc,t)*((b-a)*sinpi(v)/2)
            end
        end
        a=b
    end
    value
end

"""Map the upper half-plane to the slit rectangle. Real x uses boundary values."""
function slit_coordinate(f::SlitFilter,x::Number)
    isfinite(x) || throw(ArgumentError("finite argument required"))
    if isreal(x)
        t = Float64(real(x))
        t == -1 && return complex(-1.,f.n*f.T)
        return _trace_at(0<=t<=1 ? f.positive : f.negative,_slit_real_log(t))
    end
    imag(x)<0 && return conj(slit_coordinate(f,conj(x)))
    z = ComplexF64(x)
    ξ,φ = reim(log(z)-log(1-z))
    _trace_poisson(f.positive,ξ,φ)+_trace_poisson(f.negative,ξ,π-φ)
end

function evaluate(f::SlitFilter,z::Number;method=:theta)
    method==:theta || throw(ArgumentError("slit filters use :theta"))
    isfinite(z) || throw(ArgumentError("finite argument required"))
    if isreal(z)
        x = Float64(real(z))
        i = searchsortedlast(f.endpoints,x)
        if isodd(i) || (i>0 && f.endpoints[i]==x)
            return wall_values(f,x,(i+1)÷2)
        end
        u = slit_coordinate(f,x)
        level = round(Int,imag(u)/f.T)
        if abs(real(u))<=2e-12
            isodd(level) && throw(DomainError(x,"direct pole or unresolved slit coordinate"))
            return (;direct=0.,reciprocal=Inf,method)
        end
        a,b = _pair(real(u),f.T,elliptic_constants(f.T))
        direct,reciprocal = isodd(level) ? (real(b),real(a)) : (real(a),real(b))
        return (;direct,reciprocal,method)
    end
    u = slit_coordinate(f,z)
    direct,reciprocal = _pair(u,f.T,elliptic_constants(f.T))
    (;direct,reciprocal,method)
end
