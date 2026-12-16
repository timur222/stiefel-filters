# A mark represents a right angle, including the prime end of a free slit.
struct _Mark
    sheet::Int
    w::ComplexF64
    bank::Int
end

# Walk from -1 to 1+iH₁ twice. The positive chain goes counterclockwise,
# the negative one clockwise. At a paired mouth we change sheet without
# changing the wall, direction or global ordinate.
function _glue_chain(sheets,branch)
    marks = _Mark[_Mark(1,branch,1)]
    i,side,y = 1,branch,0.
    while true
        S = sheets[i]
        dir = branch*side
        next = nothing
        stop = dir>0 ? S.H : 0.
        for p in S.ports
            c = p.cut
            if c.side==side && 0<dir*(c.y-y)<dir*(stop-y)
                stop,next = c.y,p
            end
        end
        if !isnothing(next) && next.peer!=0
            i = next.peer
            y = only(t.cut.y for t in sheets[i].ports if t.id==next.id)
            continue
        end
        y = stop
        push!(marks,_Mark(i,complex(side,y),-dir))
        if isnothing(next)
            i==1 && break
            side = -side
        end
        push!(marks,_Mark(i,complex(side,y),dir))
    end
    marks
end

function _glue_geometry(sheets,T)
    L,R = _glue_chain(sheets,-1),_glue_chain(sheets,1)
    marks = [reverse(L);R]
    vertices = [a.w+im*T*sheets[a.sheet].shift for a in marks]
    targets = Int.(real.(vertices[1:2:end]))
    counts = round.(Int,abs.(imag.(vertices[2:2:end]-vertices[1:2:end]))/T)
    direction = diff(targets).÷2
    (;marks,vertices,targets,counts,direction,q=length(L)÷2)
end

# Raw Abel vectors at the 2g+2 corners determine the a-period
# normalization and the b-periods. v(e₁)=0, v(e₂ⱼ₊₁)-v(e₂ⱼ)=Eⱼ/2.
function _glue_periods(sheets,geometry,p)
    maps = _glue_layers(sheets,p)
    (;marks,vertices,direction) = geometry
    g = length(direction)
    V = hcat([_glue_primitive(maps[a.sheet],a.w,a.bank) for a in marks]...)
    A = 2real.(V[:,3:2:end-1]-V[:,2:2:end-2])
    mix = inv(A)
    v = mix*V
    raw = -2imag.(v[:,2:2:end-2])
    omega = (raw+transpose(raw))/2
    # Compare every marked corner with its half-period, including both
    # banks of each free slit, and check the prescribed developed heights.
    B = zeros(ComplexF64,g,2g+2)
    for j in 1:g
        B[j,2j+1:end] .= .5
        B[:,2j:2j+1] .-= (im/2).*omega[:,j]
    end
    err = max(maximum(abs,v-B),maximum(abs,vertices .- vertices[1] .- 4transpose(B)*direction))
    for (i,M) in enumerate(maps), t in M.sheet.ports
        0<t.peer<i && continue
        c = t.cut
        other = t.peer==0 ? nothing : maps[t.peer]
        y = isnothing(other) ? 0. : only(b.cut.y for b in other.sheet.ports if b.id==t.id)
        for j in 0:p, bank in (-1,1)
            x = c.side+c.d*cospi(j/(2p))
            a = _glue_primitive(M,complex(x,c.y),bank)
            if isnothing(other)
                b = _glue_primitive(M,complex(c.side,c.y),bank)
                err = max(err,maximum(abs,mix*imag.(a-b)))
            else
                b = _glue_primitive(other,complex(x,y),-bank)
                err = max(err,maximum(abs,mix*(a-b)))
            end
        end
    end
    (;maps,mix,omega,branch_aj=Matrix(transpose(B)),err)
end

# Y=X/(1-X). For a set A of g-1 auxiliary marks, the quotient squared
# has divisor 2P_{2q} - 2P_{2g+2}. At P₁ its value must be -1/2.
# Two disjoint sets avoid simultaneous zeros at the auxiliary marks.
struct _GlueChart
    numerator::Tuple{Vector{Int},Vector{Int}}
    denominator::Tuple{Vector{Int},Vector{Int}}
    a::ComplexF64
    b::ComplexF64
end

function _glue_charts(omega,q)
    g = size(omega,1)
    map(0:min(g-1,1)) do k
        A = _slit_labels(g,q,k)
        s,t = _slit_char(g,[A;2q]),_slit_char(g,[A;2g+2])
        a = _riemann_theta(omega,zeros(g),s).value
        b = _riemann_theta(omega,zeros(g),t).value
        _GlueChart(s,t,a,b)
    end
end

function _glue_quotient(c,v)
    best,x = 0.,0.0im
    for chart in c.charts
        a = _riemann_theta(c.omega,v,chart.numerator).value * chart.b
        b = _riemann_theta(c.omega,v,chart.denominator).value * chart.a
        scale = max(abs(a),abs(b))
        if scale>best
            best = scale
            x = a^2/(a^2-2b^2)
        end
    end
    best>1e-22 || throw(GeometryError("unresolved theta projection of the glued surface"))
    x
end

"""The marked hyperelliptic curve and the Abel map on every sheet."""
struct GluedSurface
    sizes::Vector{Int}
    T::Float64
    glues::Vector{_GlueSpec}
    cuts::Vector{_CutSpec}
    order::Int
    maps::Vector{_GlueMap}
    mix::Matrix{Float64}
    omega::Matrix{Float64}
    branch_aj::Matrix{ComplexF64}
    vertices::Vector{ComplexF64}
    direction::Vector{Int}
    q::Int
    targets::Vector{Int}
    counts::Vector{Int}
    charts::Vector{_GlueChart}
    diagnostics::NamedTuple
end

source_genus(c::GluedSurface) = length(c.direction)

"""Compute iΩ and a basis of normalized Abel integrals without knowing X or its prevertices."""
function glued_surface(n::Integer,tau;glues=(),cuts=(),order=nothing)
    T = _period_tau(tau)
    sizes,G,C,sheets = _glue_data(n,T,glues,cuts)
    geometry = _glue_geometry(sheets,T)
    (;vertices,direction,q,targets,counts) = geometry
    length(targets)==2length(sheets)+length(C) && sum(counts)==2sum(sizes) ||
        throw(GeometryError("inconsistent wall count or height in glued geometry"))
    isnothing(order) || (order isa Int && order>=2) ||
        throw(ArgumentError("glue requires --order of at least two"))
    p = something(order,16)
    data = _glue_periods(sheets,geometry,p)
    while isnothing(order) && data.err>1e-11 && p<128
        p *= 2
        data = _glue_periods(sheets,geometry,p)
    end
    (;maps,mix,omega,branch_aj,err) = data
    err<=1e-8 || throw(GeometryError("gluing residual $err at order $p, increase --order"))
    h = hyperelliptic_report(omega)
    _check_slit_nulls(h)
    info = (;glue_residual=err,hyperelliptic=h,unknowns=p*(2length(G)+length(C)))
    charts = _glue_charts(omega,q)
    GluedSurface(sizes,T,G,C,p,maps,mix,omega,branch_aj,vertices,direction,q,
                 targets,counts,charts,info)
end

# A free slit has two real prime ends. Both open banks of a seam and its
# tip map into the open half-plane. Only the mouths stay on the boundary.
function _glue_point(c,i,w,bank)
    1<=i<=length(c.maps) || throw(ArgumentError("unknown sheet $i"))
    bank in (:above,:below) || throw(ArgumentError("choose :above or :below"))
    M = c.maps[i]
    H = M.sheet.H
    x,y = reim(ComplexF64(w))
    abs(y-H)<=4eps(H) && (y=H)
    -1<=x<=1 && 0<=y<=H || throw(ArgumentError("point outside sheet $i"))
    edge = abs(x)==1 || y==0 || y==H
    for p in M.sheet.ports
        a = p.cut
        if abs(y-a.y)<=4eps(a.y) && 0<=(x-a.side)/a.d<=1+8eps(Float64)
            y = a.y
            edge |= p.peer==0
            break
        end
    end
    w = complex(x,y)
    v = c.mix*_glue_primitive(M,w,bank==:above ? 1 : -1)
    u = w+im*M.sheet.shift*c.T
    coordinate_error = abs(c.vertices[1]+4sum(c.direction.*v)-u)
    coordinate_error<=5e-8 || throw(GeometryError("Abel coordinate residual $coordinate_error"))
    (;v,edge,coordinate_error)
end

"""Map a local point on sheet i by a quotient of genus-g Riemann theta functions."""
function riemann_projection(c::GluedSurface,i::Integer,w::Number;bank=:above,details=false)
    (;v,edge,coordinate_error) = _glue_point(c,i,w,bank)
    x = _glue_quotient(c,v)
    if edge
        abs(imag(x))<=2e-8*max(1.,abs2(x)) || throw(GeometryError("nonreal boundary projection at $w"))
        x = real(x)
    end
    isfinite(x) && (edge || imag(x)>0) ||
        throw(GeometryError("unresolved upper half-plane projection on sheet $i at $w"))
    details || return x
    locus_error = _slit_locus_error(c,v)
    locus_error<=5e-8 || throw(GeometryError("Abel image residual $locus_error"))
    (;x,v,locus_error,coordinate_error)
end
