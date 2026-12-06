# Numerical examples for §§8–9 and Appendix A of docs/three_bands/phi-proof.pdf.
include("verify_circle_welding.jl")

# The charts in the example are shifted by -F.inside[1]. In the reciprocal
# coordinate the exterior map is [P(u):u], including its pole at u=0.
function chart_bounds(F)
    P = [1.0; -F.inside[1]; F.outside]
    tail = sum(abs, @view P[2:end])
    r = 1 / (2 * (1 + tail))
    minimum_denominator = max(max(0, 1-tail)^2, min(0.25, r^2))
    external = (sum(abs, P) + sum(j*abs(P[j+1]) for j in 1:(length(P)-1))) /
               minimum_denominator
    internal = sum(j*abs(F.inside[j+1]) for j in 1:(length(F.inside)-1))
    (; P, speed=max(internal, external))
end

"""Locate an auxiliary spherical value on the two physical half-disks by subdivision.

The supplied tolerance bounds the mesh scale. A certificate for the exact welding
also requires an independent bound on the error of the input maps (Appendix A).
"""
function dyadic_circle_address(F, Z, tolerance)
    0 < tolerance < 1 || throw(ArgumentError("expected a tolerance between 0 and 1"))
    T = typeof(float(tolerance))
    Z = imag(Z)>0 ? conj(Z) : Z
    zn, zd = abs(Z)>1 ? (one(Z), inv(Z)) : (Z, one(Z))
    target_norm = hypot(abs(zn), abs(zd))
    P, speed = chart_bounds(F)
    function discrepancy(j, u)
        a, b = j==1 ? (inner(F,u), one(u)) : (evalpoly(u,P), u)
        abs(a*zd - b*zn) / (hypot(abs(a),abs(b))*target_norm)
    end

    cells = [(j, T(left), T(j==1 ? -1 : 0)) for j in (1,2) for left in (-1,0)]
    levels = 0
    side = one(T)
    while !isempty(cells)
        levels += 1
        half = side/2
        children = empty(cells)
        best = nothing
        for (j,x,y) in cells
            nearest = complex(clamp(zero(T),x,x+side),clamp(zero(T),y,y+side))
            abs(nearest)>1 && continue
            centre = complex(x+half,y+half)
            u = abs(centre)<=1 ? centre : nearest
            error = discrepancy(j,u)
            error <= sqrt(T(2))*speed*side + 2tolerance || continue
            if side < 2tolerance
                if isnothing(best) || error < best.residual
                    best = (;block=j,u,residual=error,levels)
                end
            else
                (x+half==x || y+half==y) && throw(ArgumentError("grid has reached coordinate precision"))
                for a in (x,x+half), b in (y,y+half)
                    push!(children,(j,a,b))
                end
            end
        end
        !isnothing(best) && return best
        cells = children
        side = half
    end
    error("no cell passed the residual bound at this tolerance")
end

# Keep the integration endpoint away from the real branch points as in A.5.
# The required displacement in the half-disk is at most 2*tolerance.
function subdivided_preimage(g,F,marks,z;tolerance=2.0^-30)
    imag(z)>0 || throw(ArgumentError("expected an interior point of the upper half-plane"))
    result = dyadic_circle_address(F,auxiliary_coordinate(marks,z),tolerance)
    j, u = result.block, result.u
    direction = j==1 ? -1 : 1
    if abs(u)>1-tolerance/2 || direction*imag(u)<tolerance/2
        u = (1-tolerance)*u + tolerance*direction*im/2
    end
    j, rectangle_address(g,j,u)
end

function verify_phi_proof()
    geometry = circle_geometry(20,10)
    F = circle_maps(geometry,40,251)
    marks = physical_marks(geometry,F)
    z = complex(-2.5557358399613259e-7, 7.5332062796558222e-7)
    j, zeta = circle_preimage(geometry,F,marks,z;panels=384)
    @printf("Contour, Q=384: block %d, zeta %.13g %+.13gi\n",j,real(zeta),imag(zeta))
    @assert j==2 && abs(zeta-(0.40520848511202-4.6956274045918im))<1e-11

    block, approximation = subdivided_preimage(geometry,F,marks,z)
    @assert block==j && abs(approximation-zeta)<1e-8
    @printf("Subdivision at the same z: rectangular difference %.3g\n",abs(approximation-zeta))

    t = -1.273
    phase = geometry.gamma(t)
    tolerance = 2.0^-30
    for (j,r) in ((1,0.96),(2,0.96),(2,1.0))
        u = r * cis(j==1 ? phase : -t)
        Z = j==1 ? inner(F,u) : outer(F,inv(u))
        result = dyadic_circle_address(F,Z,tolerance)
        if r==1
            # The two boundary representatives describe the same point.
            expected = cis(result.block==1 ? phase : -t)
        else
            @assert result.block==j
            expected = u
        end
        @assert abs(result.u-expected) < 8tolerance
        @printf("Subdivision, radius %.2f: block %d, chart error %.3g, chordal residual %.3g\n",
                r,result.block,abs(result.u-expected),result.residual)
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    verify_phi_proof()
end
