# The lift of each marked prevertex is (β - iΩα)/2, with base point 1.
# No layer densities, boundary traces, or preimages of query points enter
# the genus-g inversion.
struct SlitSurface
    omega::Matrix{Float64}
    direction::Int
    branch_aj::Matrix{ComplexF64}
    vertices::Vector{ComplexF64}
    tips::Vector{ComplexF64}
    diagnostics::NamedTuple
end

source_genus(c::SlitSurface) = size(c.omega,1)
_slit_char(g,S) = branch_characteristic(g,[collect(3:2:2g+1); collect(S)])

function _marked_surface(omega,q,vertices,tips,report)
    g = size(omega,1)
    v = zeros(ComplexF64,2g+2,g)
    for j in 1:2g+2
        a,b = branch_characteristic(g,(j,))
        v[j,:] = (b-im*omega*a)/2
    end
    SlitSurface(omega,q,v,vertices,tips,report)
end

"""Construct a reusable marked genus-g surface with period matrix im*c.omega."""
function riemann_surface(f::SlitFilter; order=64)
    data = _slit_periods(f;order)
    omega,q = data.omega,data.direction
    h = hyperelliptic_report(omega)
    _check_slit_nulls(h)
    vertices = ComplexF64[]
    for (j,a) in enumerate(f.walls)
        append!(vertices, j<=q ? (a.stop,a.start) : (a.start,a.stop))
    end
    tips = ComplexF64[complex(c.cut.side+c.cut.d,c.cut.y) for c in f.layers]
    _marked_surface(omega,q,vertices,tips,(;period_error=data.period_error,hyperelliptic=h))
end

function _check_slit_nulls(h)
    h.max_null <= 2e-9*sqrt(h.max_theta_squared) &&
    h.max_null_squared <= 2e-12*h.max_theta_squared ||
        throw(GeometryError("marked hyperelliptic theta-null equations failed"))
    h.min_nonzero > 2e-14*sqrt(h.max_theta_squared) ||
        throw(GeometryError("a required nonzero theta constant is unresolved"))
end

# Two disjoint sets of g-1 branch points. Both omit the three normalizing
# marks 1, 2q, 2g+2. Switch sets to avoid a common zero of the quotient.
_slit_labels(g,q,k) = [2j+k for j in 1:g if j!=q]
function _slit_quotient(c,v)
    g,q = source_genus(c),c.direction
    base = c.branch_aj[2q,:]
    best,x = 0.,0.0im
    for k in 0:min(1,g-1)
        A = _slit_labels(g,q,k)
        s,t = _slit_char(g,[A;1]),_slit_char(g,[A;2g+2])
        a = _riemann_theta(c.omega,v,s).value * _riemann_theta(c.omega,base,t).value
        b = _riemann_theta(c.omega,v,t).value * _riemann_theta(c.omega,base,s).value
        scale = max(abs(a),abs(b))
        if scale>best
            best = scale
            x = (a^2-b^2)/(a^2+b^2)
        end
    end
    best>1e-22 || throw(GeometryError("theta projection is ill-conditioned"))
    x
end

# A global test by short chains of translates. See docs/four_bands/riemann-slits.md.
function _slit_loci(g)
    g==1 && return Vector{Int}[]
    r = g-2
    shifts = [Int[]]
    for k in 0:1
        B = [2j+k for j in 1:r]
        for j in 1:r
            A = filter(!=(B[j]),B)
            push!(shifts,B[1:j],A,[A;2r+2])
        end
    end
    unique(shifts)
end

function _slit_locus_error(c,v)
    g = source_genus(c)
    maximum((abs(_riemann_theta(c.omega,v,_slit_char(g,S)).value)
             for S in _slit_loci(g));init=0.)
end

function _slit_equations(omega,chars,v)
    g = length(v)
    r = zeros(ComplexF64,length(chars))
    J = zeros(ComplexF64,length(chars),g)
    for (i,s) in enumerate(chars)
        a = _riemann_theta(omega,v,s)
        r[i] = a.value
        J[i,:] = a.gradient
    end
    r,J
end

# First-order prediction in the free coordinates, followed by Newton steps.
# Reject large corrections (possible switch of inverse sheet) and bisect.
function _slit_step(c,chars,v,J,t,free,q=c.direction)
    D = J[:,free]
    cond(D) < 1e12 || return nothing
    trial = copy(v)
    trial[free] -= (D \ J[:,q])*(t-v[q])
    trial[q] = t
    distance = norm(trial-v,Inf)
    distance<=0.14 || return nothing
    for _ in 1:10
        r,M = _slit_equations(c.omega,chars,trial)
        F = M[:,free]
        cond(F) < 1e13 || return nothing
        correction = F \ r
        step = norm(correction,Inf)
        step <= 0.6distance+1e-10 || return nothing
        trial[free] -= correction
        step <= 1e-12 && return trial,M
    end
    nothing
end

# Segments from the endpoint of a wall of the same horizontal layer stay
# in the polygon. At a slit mouth retain only the requested prime end.
function _slit_start(c,w,bank)
    y,H = imag(w),imag(c.vertices[1])
    above = y<H && (y==0 || bank==:above)
    ys = imag.(c.vertices)
    lo = maximum(a for a in ys if a<y || (above && a==y))
    hi = minimum(a for a in ys if a>y || (!above && a==y))
    candidates = Int[]
    for (j,a) in enumerate(c.vertices)
        side = j<=2c.direction ? -1 : 1
        inward = isodd(j) ? side : -side
        ((imag(a)==lo && inward==1) || (imag(a)==hi && inward==-1)) || continue
        if abs(imag(a)-y)<(hi-lo)/4 && 0<imag(a)<H && a!=w
            # Starting along a bank is safe only up to the nearest tip.
            any(t->imag(t)==imag(a) && min(real(a),real(w))<real(t)<max(real(a),real(w)),c.tips) && continue
        end
        push!(candidates,j)
    end
    candidates[argmin(abs.(c.vertices[candidates].-w))]
end

function _slit_continue(c,w,j)
    g,q = source_genus(c),c.direction
    v = c.branch_aj[j,:]
    delta = w-c.vertices[j]
    iszero(delta) && return v,0
    z = v[q]
    if g==1
        v[q] += delta/4
        return v,1
    end
    # Use the chart which omits the starting point.
    B = _slit_labels(g,q,iseven(j) ? 1 : 0)
    chars = [_slit_char(g,filter(!=(i),B)) for i in B]
    free = filter(!=(q),1:g)
    _,J = _slit_equations(c.omega,chars,v)
    t,dt = 0.,min(1.,.22/abs(delta))
    for steps in 1:1024
        u = min(1.,t+dt)
        u>t || break
        result = _slit_step(c,chars,v,J,z+u*delta/4,free)
        if isnothing(result)
            dt /= 2
            continue
        end
        v,J = result
        t = u
        t==1 && return v,steps
        dt = min(1-t,1.6dt,.3/abs(delta))
    end
    throw(GeometryError("Jacobian continuation stalled at fraction $t of the path to $w"))
end

"""
    riemann_projection(c, w; bank=:above, details=false)

Map the slit rectangle to the normalized upper half-plane by genus-g
theta inversion. With details=true also return the lifted Abel vector,
global theta residual, coordinate residual and number of continuation steps.
"""
function riemann_projection(c::SlitSurface,point::Number; bank=:above,details=false)
    bank in (:above,:below) || throw(ArgumentError("choose :above or :below"))
    w = ComplexF64(point)
    H = imag(c.vertices[1])
    # A decimal CLI ordinate may differ by one ulp from a product level*T.
    for z in c.vertices
        if abs(imag(w)-imag(z)) <= 8eps(max(1.,abs(imag(z))))
            w = complex(real(w),imag(z))
            break
        end
    end
    -1<=real(w)<=1 && 0<=imag(w)<=H || throw(ArgumentError("point outside rectangle"))
    tip = findfirst(t->abs(w-t)<=2e-13,c.tips)
    v,steps = if isnothing(tip)
        _slit_continue(c,w,_slit_start(c,w,bank))
    else
        _slit_tip(c,tip<c.direction ? c.direction-tip : tip+1)
    end
    locus_error = _slit_locus_error(c,v)
    coordinate_error = abs(4v[c.direction]-1+im*H-w)
    max(locus_error,coordinate_error)<=5e-8 ||
        throw(GeometryError("Jacobian localization failed at $point"))
    x = _slit_quotient(c,v)
    onedge = !isnothing(tip) || abs(real(w))==1 || imag(w)==0 || imag(w)==H ||
             any(i->imag(c.tips[i])==imag(w) && (i<c.direction ?
                 real(w)<=real(c.tips[i]) : real(w)>=real(c.tips[i])),eachindex(c.tips))
    if onedge
        abs(imag(x))<=2e-8*max(1.,abs(x)) || throw(GeometryError("nonreal boundary projection at $point"))
        x = real(x)
    end
    isfinite(x) && imag(x)>=-2e-8*max(1.,abs(x)) ||
        throw(GeometryError("projection left the upper half-plane at $point"))
    details ? (;x,v,locus_error,coordinate_error,steps) : x
end

# The gap differential dv_j has one simple zero in each other gap and
# no zero on gap j. Use v_j as parameter there, including at the tip.
function _slit_tip(c,j)
    g,q = source_genus(c),c.direction
    free = filter(!=(j),1:g)
    k = findfirst(==(q),free)
    B = _slit_labels(g,j,0)
    chars = [_slit_char(g,filter(!=(i),B)) for i in B]
    function state(v)
        r,J = _slit_equations(c.omega,chars,v)
        slope = -(J[:,free] \ J[:,j])[k]
        maximum(abs,r)<1e-8 && abs(imag(slope))<1e-8 ||
            throw(GeometryError("lost real gap $j on the Jacobian"))
        (;v,J,s=real(v[j]),d=real(slope))
    end
    a,b = state(c.branch_aj[2j,:]),state(c.branch_aj[2j+1,:])
    a.d*b.d<0 || throw(GeometryError("cannot bracket tip on gap $j"))
    for step in 1:100
        # Safeguarded secant for dv_q/dv_j = 0.
        h = (b.s-a.s)*clamp(a.d/(a.d-b.d),.15,.85)
        s = a.s+h
        start = h<=(b.s-a.s)/2 ? a : b
        while true
            trial = _slit_step(c,chars,start.v,start.J,complex(s,imag(start.v[j])),free,j)
            if !isnothing(trial)
                m = state(first(trial))
                (abs(m.d)<5e-14 || b.s-a.s<2e-13) && return m.v,step
                if m.d*a.d>0
                    a = m
                else
                    b = m
                end
                break
            end
            s = (s+start.s)/2
            s!=start.s || throw(GeometryError("cannot resolve tip on gap $j"))
        end
    end
    throw(GeometryError("stationary point on gap $j did not converge"))
end

"""
    riemann_surface(omega::AbstractMatrix, q::Int)

Construct the slit rectangle and the map from the marked period matrix
im*omega alone. q is the index of the gap corresponding to Im w=0.
The lengths of the slits are obtained from stationary points on the
Abel image, without computing a Green kernel or integrating differentials.
"""
function riemann_surface(omega::AbstractMatrix,q::Int)
    g = size(omega,1)
    1<=q<=g || throw(ArgumentError("direction must be in 1:g"))
    h = hyperelliptic_report(omega)
    _check_slit_nulls(h)
    Ω = Matrix{Float64}(omega)
    H = 2Ω[q,q]
    levels = H .- 2Ω[:,q]
    all(<(0),diff([H;levels[1:q]])) && all(>(0),diff([levels[q:end];H])) ||
        throw(GeometryError("period column is incompatible with the marked rectangle"))
    vertices = ComplexF64[complex(-1.,H)]
    for j in 1:g
        y = levels[j]
        near = findfirst(z->abs(imag(z)-y)<=8eps(H),vertices)
        isnothing(near) || (y=imag(vertices[near]))
        push!(vertices,complex(j<=q ? -1. : 1.,y),complex(j<q ? -1. : 1.,y))
    end
    push!(vertices,complex(1.,H))
    tips = ComplexF64[]
    c = _marked_surface(Ω,q,vertices,tips,(;hyperelliptic=h))
    # A different real marking can pass the null test. Require the actual
    # order of normalized prevertices before continuing on real gaps.
    e = [_slit_quotient(c,c.branch_aj[i,:]) for i in eachindex(vertices)]
    maximum(abs,imag.(e))<=1e-8 && all(>(0),diff(real.(e))) ||
        throw(GeometryError("incompatible order of marked branch points"))
    for j in [collect(q-1:-1:1);collect(q+1:g)]
        v,_ = _slit_tip(c,j)
        w = 4v[q]-1+im*H
        -1<real(w)<1 && abs(imag(w)-levels[j])<=1e-8 &&
            _slit_locus_error(c,v)<=1e-8 || throw(GeometryError("invalid tip on gap $j"))
        push!(tips,complex(real(w),imag(vertices[2j])))
    end
    for i in 1:q-1, j in q:g-1
        imag(tips[i])==imag(tips[j]) && real(tips[i])>=real(tips[j]) &&
            throw(GeometryError("opposing slits intersect"))
    end
    c
end
