# Invert the straightening map for the configuration in partial-rectangle-welding.pdf.
# The complex coordinate in the upper chart is t - i*y (y is depth from the lid).
include(joinpath(@__DIR__, "../../src/four_bands/StiefelFourBands.jl"))
using .StiefelFourBands
const Welding = StiefelFourBands

function seam_point(f, s)
    u = s + sum(f.coeff[j]*sinpi(j*s)/(π*j) for j in eachindex(f.coeff))
    complex(u, f.modulus-Welding._weld_remote(f, 2, s, f.h[2]))
end

function welded_address(f,s)
    first(Welding._weld_edge(f.blocks[2],f.blocks[1],f.trans,s))
end

# Values of the horizontal coordinate on the far edge (y=0), from the series
# on page 4. Only exponentially damped lower-block moments are needed here.
function far_coefficients(f,block)
    L=f.h[block]
    if block==2
        moments=f.coeff
    else
        g=f.grids.right
        lastmode=max(1,ceil(Int,40/(π*L)))
        moments=[2sum(g.mass .* cospi.(j .* g.eta)) for j in 1:lastmode]
    end
    [c*2exp(-π*j*L)/((1+exp(-2π*j*L))*π*j) for (j,c) in enumerate(moments)]
end

far_u(t,coeff) = t+sum(coeff[j]*sinpi(j*t) for j in eachindex(coeff))

# Pairs (image in the straight rectangle, local chart coordinate).
function chart_contour(f,block,panels,coeff)
    L=f.h[block]; upper=block==2
    local_z(t,y)=complex(t,upper ? -y : y)
    xs=range(0,1;length=panels+1)
    function wall(t,y)
        if y==L && (upper || t==0)
            w=seam_point(f,t)
        else
            H=Welding._weld_remote(f,block,t,y)
            w=complex(t,upper ? f.modulus-H : H)
        end
        (w,local_z(t,y))
    end
    far(t)=(complex(far_u(t,coeff),upper ? f.modulus : 0.),local_z(t,0.))
    seam(s)=(seam_point(f,s),local_z(upper ? s : welded_address(f,s),L))
    # Cluster wall nodes at the seam. At a free-edge endpoint reuse the seam value.
    wall_nodes=L .* (1 .- xs.^2)
    if upper
        return vcat(seam.(xs),wall.(1.,wall_nodes),far.(reverse(xs)),wall.(0.,reverse(wall_nodes)))
    end
    function free_edge(r)
        r==0 && return seam(1.)
        t=f.edge_end+(1-f.edge_end)*r^2
        (complex(1.,Welding._weld_remote(f,1,t,L)),local_z(t,L))
    end
    vcat(far.(xs),wall.(1.,reverse(wall_nodes)),free_edge.(reverse(xs)),
         seam.(reverse(xs)),wall.(0.,wall_nodes))
end

# Integrate linearly interpolated boundary data exactly on each image chord.
# Subtract the affine part to reduce cancellation in a tall rectangle.
function cauchy_inverse(contour,w,shift)
    total=0.0im
    angle=0.0
    for j in 1:length(contour)-1
        a,za=contour[j]; b,zb=contour[j+1]
        a==b && continue
        (a==w || b==w) && return nothing
        h=(b-a)/(a-w)
        l=log1p(h)
        abs(imag(l))==Float64(π) && return nothing
        angle+=imag(l)
        slope_weight=abs(h)<1e-4 ? h*(1/2-h*(1/3-h/4)) : 1-l/h
        total+=(za-(a-shift))*l+((zb-za)-(b-a))*slope_weight
    end
    # Near the curved seam, a coarse polygon can exclude the target.
    abs(angle-2π)<1e-6 || return nothing
    w-shift+total/(2π*im)
end

"""
    rectangle_preimage(sol,w; tol=1e-7, maxpanels=16384)

Return one or both (block,t,y) addresses of a point in the closed straight
rectangle of the primer. The upper local y increases downwards from the lid.
For an interior point, tol controls mesh refinement of the contour integral,
independently of error in the supplied Fourier solution.
"""
function rectangle_preimage(sol,w;tol=1e-7,maxpanels=16384)
    f=sol.filter; u,v=Float64(real(w)),Float64(imag(w)); w=complex(u,v)
    f.bi==2 || throw(ArgumentError("expected the full seam in the upper block"))
    0<=u<=1 && 0<=v<=f.modulus || throw(DomainError(w,"point outside the straight rectangle"))
    tol>0 && maxpanels>=128 || throw(ArgumentError("expected tol>0 and maxpanels>=128"))
    # A sufficient monotonicity check for the computed seam, valid for this example.
    sum(abs,f.coeff)<1 || throw(ArgumentError("the simple monotonicity bound did not certify this seam"))
    s=u==0 || u==1 ? u : Welding._weld_bisect(s->real(seam_point(f,s)),u,0.,1.,true)
    level=imag(seam_point(f,s))
    if abs(v-level)<=4eps(max(1.,level))
        return [(block=1,t=welded_address(f,s),y=f.h[1]),(block=2,t=s,y=f.h[2])]
    end
    block=v<level ? 1 : 2
    L=f.h[block]; H=block==1 ? v : f.modulus-v
    coeff=far_coefficients(f,block)
    if iszero(H)
        t=u==0 || u==1 ? u : Welding._weld_bisect(t->far_u(t,coeff),u,0.,1.,true)
        return [(;block,t,y=0.)]
    end
    if u==0 || u==1
        if block==1 && u==1 && v>=sol.seam.right[1]
            # C to B traverses the free edge in decreasing chart coordinate.
            height(t)=t==f.edge_end ? level : Welding._weld_remote(f,1,t,L)
            t=Welding._weld_bisect(height,v,f.edge_end,1.,false)
            return [(;block,t,y=L)]
        end
        y=Welding._weld_bisect(y->Welding._weld_remote(f,block,u,y),H,0.,L,true)
        return [(;block,t=u,y)]
    end
    shift=block==2 ? im*f.modulus : 0im
    previous=nothing
    panels=64
    while panels<=maxpanels
        z=cauchy_inverse(chart_contour(f,block,panels,coeff),w,shift)
        if !isnothing(z) && !isnothing(previous) && abs(z-previous)<=tol
            y=block==2 ? -imag(z) : imag(z)
            if 0<real(z)<1 && 0<y<L
                return [(;block,t=real(z),y)]
            end
        end
        previous=z
        panels*=2
    end
    error("the contour integral did not stabilize at tol=$tol; increase maxpanels or refine the welding solution")
end

function halfplane_to_rectangle(target, z::Number)
    isfinite(z) && imag(z)>=0 || throw(DomainError(z, "expected a finite point in the closed upper half-plane"))
    k = BigFloat(target.q)
    point = Complex{BigFloat}(z)
    if isreal(point) && k <= abs(point) <= 1
        wall = real(point)>0 ? 1.0 : 0.0
        return complex(wall, Welding._weld_height(target, real(point)))
    end
    # J(1+iM-w)=-k/J(w). Fold to the lower half of the rectangle so that
    # arguments close to the pole at the middle of the lid remain resolved.
    upper = abs(point)>sqrt(k)
    reduced = upper ? -k/point : point
    s = reduced/k
    # arcsn(s,k) = s RF(1-s²,1-k²s²,1), on the branch through zero.
    elliptic = s*Welding._zolo_rf((1-s)*(1+s), (1-reduced)*(1+reduced), one(k))
    w = (1 + elliptic/target.K)/2
    u, v = upper ? (1-real(w), target.M-imag(w)) : (real(w), imag(w))
    result = complex(Float64(u), Float64(v))
    if !isreal(point) && !(0<real(result)<1 && 0<imag(result)<target.M)
        error("the interior point is closer to the rectangle boundary than the computed coordinates resolve")
    end
    result
end

"""Evaluate Φ at z in the half-plane, in the welding normalization of the primer."""
function phi_value(sol, z::Number; kwargs...)
    sol.normalization==:welding && !sol.reflected ||
        throw(ArgumentError("expected the unreflected welding normalization of the primer"))
    rectangle_preimage(sol, halfplane_to_rectangle(sol.target, z); kwargs...)
end

if abspath(PROGRAM_FILE)==@__FILE__
    halfplane = length(ARGS)==3 && ARGS[1]=="--half-plane"
    halfplane || length(ARGS)==2 ||
        error("usage: inverse_rectangle.jl u v   or   inverse_rectangle.jl --half-plane real_z imag_z")
    sol=oscillating_threebands(1000,0.1;weights=(1.,1.,0.5),upper_tiles=500,normalization=:welding)
    if halfplane
        z = complex(parse(BigFloat,ARGS[2]), parse(BigFloat,ARGS[3]))
        println(phi_value(sol,z))
    else
        println(rectangle_preimage(sol,complex(parse(Float64,ARGS[1]),parse(Float64,ARGS[2]))))
    end
end
