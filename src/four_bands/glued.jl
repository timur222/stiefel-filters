"""A rational filter obtained from a marked surface by genus-g theta projection."""
struct GluedFilter
    n::Int
    T::Float64
    sizes::Vector{Int}
    glues::Vector{_GlueSpec}
    cuts::Vector{_CutSpec}
    order::Int
    surface::GluedSurface
    product::_GlueProduct
    targets::Vector{Int}
    counts::Vector{Int}
    endpoints::Vector{Float64}
    diagnostics::NamedTuple
end

riemann_surface(f::GluedFilter) = f.surface
source_genus(f::GluedFilter) = source_genus(f.surface)
_wall_target(f::GluedFilter,j) = f.targets[j]
_plot_counts(f::GluedFilter) = f.counts

function _glue_prevertices(c)
    e = [_glue_quotient(c,v) for v in eachrow(c.branch_aj)]
    maximum(abs,imag.(e))<=1e-8 || throw(GeometryError("nonreal theta prevertices"))
    E = real.(e)
    E[1],E[2c.q],E[end] = -1.,0.,1.
    all(isfinite,E) && all(>(0),diff(E)) ||
        throw(GeometryError("glued band endpoints coalesce at Float64 precision"))
    E
end

# Each lattice point on the axis Re w=0 gives a zero or pole. Count each
# horizontal outer edge once. At a paired cut, taking :above on BOTH
# sheets visits both points, with multiplicity two at the ramification.
function _glue_divisor(c)
    z,p = ComplexF64[],ComplexF64[]
    for (i,M) in enumerate(c.maps), k in 0:c.sizes[i]
        roots = iseven(k+M.sheet.shift) ? z : p
        w = complex(0.,k*c.T)
        x = riemann_projection(c,i,w)
        push!(roots,x)
        if 0<k<c.sizes[i]
            free = any(t->t.peer==0 && t.cut.level==k && abs(t.cut.d)>=1,M.sheet.ports)
            push!(roots,free ? riemann_projection(c,i,w;bank=:below) : conj(x))
        end
    end
    length(z)==length(p)==sum(c.sizes) || throw(GeometryError("incorrect divisor degree"))
    z,p
end

"""
    glued_filter(n, T; glues=[], cuts=[], order=nothing)

Sheet 1 has n tiles. Each (parent, side, level, depth, child_n, child_level)
adds a new sheet along a matched pair of slits. Both copies start on the
given side (:left or :right). Levels may differ by an integer. A free slit
is (sheet, side, integer level, depth). Depths are lengths in (0,2).
"""
glued_filter(n::Integer,tau;kwargs...) = glued_filter(glued_surface(n,tau;kwargs...))

function glued_filter(c::GluedSurface)
    E = _glue_prevertices(c)
    z,p = _glue_divisor(c)
    amp = elliptic_constants(c.T)
    product = _glue_product(z,p,0.,-amp.scale,amp)
    # Independent corner check, including the global tile parity.
    err = 0.
    for (x,w) in zip(E,c.vertices)
        level = round(Int,imag(w)/c.T)
        expected = real(w)*(iseven(level) ? amp.scale : 2/(1+amp.k))
        err = max(err,abs(_glue_eval(product,x).direct-expected))
    end
    err<=1e-7 || throw(GeometryError("root product error $err, check projection conditioning or increase --order"))
    info = (;c.diagnostics...,product_error=err)
    GluedFilter(sum(c.sizes),c.T,c.sizes,c.glues,c.cuts,c.order,c,product,
                c.targets,c.counts,E,info)
end

glued_projection(f::GluedFilter,i::Integer,w::Number;kwargs...) =
    riemann_projection(f.surface,i,w;kwargs...)

# Only an explicit inverse query needs a lift over x. Use the algebraic
# integral as a predictor for its branch, then solve the theta equations.
# Neither the forward map nor synthesis and plotting call the predictor.
function _glue_predictor(f,x)
    _,mix,_ = _slit_period_basis(f.endpoints,32)
    _slit_abel((;e=f.endpoints,mix,branch_aj=f.surface.branch_aj),x;order=24)
end

function _glue_inverse(c,x,v,j)
    g = source_genus(c)
    B = _slit_labels(g,c.q,iseven(j) ? 1 : 0)
    chars = [_slit_char(g,filter(!=(k),B)) for k in B]
    for _ in 1:6
        r,J = _slit_equations(c.omega,chars,v)
        best = 0.
        row = zeros(ComplexF64,g)
        value = 0.0im
        for chart in c.charts
            s = _riemann_theta(c.omega,v,chart.numerator)
            t = _riemann_theta(c.omega,v,chart.denominator)
            a,b = chart.b*s.value,chart.a*t.value
            scale = max(abs(a),abs(b))
            if scale>best
                best = scale
                # (x-1)*a² - 2x*b² = 0, with common theta scaling.
                value = ((x-1)*a^2-2x*b^2)/scale^2
                row = (2(x-1)*a*chart.b*s.gradient-4x*b*chart.a*t.gradient)/scale^2
            end
        end
        best>1e-22 || break
        step = [J;transpose(row)] \ [r;value]
        norm(step,Inf)<0.02 || break
        v -= step
        norm(step,Inf)<1e-12 && return v
    end
    abs(_glue_quotient(c,v)-x)<=1e-8*max(1.,abs(x)) && _slit_locus_error(c,v)<=1e-8 && return v
    throw(GeometryError("inverse theta projection failed at $x"))
end

"""Develop the inverse map in the global coordinate w + i*T*shift of the sheet."""
function glued_coordinate(f::GluedFilter,x::Number)
    isfinite(x) || throw(ArgumentError("finite argument required"))
    imag(x)<0 && return conj(glued_coordinate(f,conj(x)))
    c = f.surface
    j = argmin(abs.(f.endpoints .- x))
    x==f.endpoints[j] && return c.vertices[j]
    v = _glue_inverse(c,ComplexF64(x),_glue_predictor(f,x),j)
    c.vertices[1]+4sum(c.direction.*v)
end

function evaluate(f::GluedFilter,x::Number;method=:theta)
    method==:theta || throw(ArgumentError("glued filters use :theta"))
    _glue_eval(f.product,x)
end

function height_tiles(f::GluedFilter,x::Real,j::Integer)
    1<=j<=length(f.targets) || throw(ArgumentError("invalid band number"))
    a,b = f.endpoints[2j-1:2j]
    a<=x<=b || throw(ArgumentError("point outside glued band $j"))
    c = f.surface
    x==a && return round(imag(c.vertices[2j-1])/f.T)
    x==b && return round(imag(c.vertices[2j])/f.T)
    # Optional phase diagnostic, separate from the rational function value.
    v = _glue_predictor(f,x)
    imag(c.vertices[1]+4sum(c.direction.*v))/f.T
end

function wall_values(f::GluedFilter,x::Real,j::Integer)
    t = height_tiles(f,x,j)
    target = f.targets[j]
    r = evaluate(f,x)
    info = _wall_values_at(t,f.T,target)
    (;info...,r...)
end
