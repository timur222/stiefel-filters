# Run from the repository root with
# julia --project=. tools/diagnostics/check_theta_lift.jl
#
# Cubic example in docs/four_bands/glued-optimality.md, sections 2 and 6–7.
# R is used to specify the branch set and to check answers, never to
# evaluate the Abel vector, choose the Newton seed, or recover x from U.
include(joinpath(@__DIR__, "..", "..", "src", "four_bands", "StiefelFourBands.jl"))
using .StiefelFourBands
using LinearAlgebra
const FB = StiefelFourBands

cubic(x) = 3x*(x^2-2)/(x^2-3)

function bracketed_root(f, left, right)
    sign_left = signbit(f(left))
    @assert sign_left != signbit(f(right))
    for _ in 1:56
        middle = (left + right) / 2
        if signbit(f(middle)) == sign_left
            left = middle
        else
            right = middle
        end
    end
    (left + right) / 2
end

function cubic_curve()
    u = bracketed_root(x -> cubic(x)-0.5, 0., 1.)
    v = bracketed_root(x -> cubic(x)-0.5, 1., sqrt(2.))
    w = bracketed_root(x -> cubic(x)+0.5, sqrt(2.), 1.5)
    e = [-1.5,-w,-v,-u,u,v,w,1.5]
    raw, mix, closure_error = FB._slit_period_basis(e,64)
    @assert max(closure_error,maximum(abs,raw-transpose(raw))) < 1e-12
    omega = (raw+transpose(raw))/2
    FB._check_slit_nulls(hyperelliptic_report(omega))
    q = 2
    marks = FB._marked_surface(omega,q,ComplexF64[],ComplexF64[],(;))
    (;e, mix, omega, q, marks, branch_aj=marks.branch_aj, charts=FB._glue_charts(omega,q))
end

# The projective theta quotient maps e₁,e₄,e₈ to -1,0,1. Undo it to
# recover the argument of the cubic in the original coordinates.
function project(c, v)
    X = FB._glue_quotient(c,v)
    h, z = c.e[end], c.e[2c.q]
    (h*X+z)/(1+X*z/h)
end

# R(e₁) = 3/2. With this choice of sign of the Abelian differential,
# the first wall goes from U₀ = 1+iT to 1. The three gaps have real
# increments 2,-2,2 and the A-period vector of dU/4 is p = (1,-1,1).
tile(U,T) = 0.5*FB.elliptic_value(U,T)
develop(v,p,U0) = U0 + 4sum(p .* v)

# Independent local inversion near the marked corner e₁. Two theta
# equations cut out the curve locally at v=0. The third equation fixes
# U in the universal cover. The same seed need not work far from e₁.
function near_corner(c, p, U0, U)
    v = zeros(ComplexF64,3)
    chars = [FB._slit_char(3,[i]) for i in (2,6)]
    for _ in 1:12
        r,J = FB._slit_equations(c.omega,chars,v)
        step = [J; transpose(p)] \ [r; (develop(v,p,U0)-U)/4]
        v -= step
        norm(step,Inf) < 1e-13 && return v
    end
    error("Local theta inversion failed at U = $U")
end

function main()
    c = cubic_curve()
    T = bracketed_root(t -> elliptic_constants(t).mu - 0.5, 0.1, 3.)
    U0 = 1 + im*T
    p = [1,-1,1]
    # For Π=iΩ and λ=iT/2 we have Πp=λp, q=r=0, s=p and pᵀs=3.
    period_error = norm(c.omega*p - (T/2)*p,Inf)
    @assert dot(p,p) == 3
    points = ComplexF64[-1.62+0.18im, -1.42+0.04im, -0.75+0.3im,
                         0.1+0.4im, 0.82+0.15im, 1.44+0.08im, 1.7+0.3im]
    projection_error = value_error = locus_error = 0.
    for x in points
        v = FB._slit_abel(c,x; order=64)
        projection_error = max(projection_error,abs(project(c,v)-x))
        value_error = max(value_error,abs(tile(develop(v,p,U0),T)-cubic(x)))
        locus_error = max(locus_error, FB._slit_locus_error(c.marks,v))
    end

    # These inputs are prescribed directly in the U-plane, with neither
    # a known x nor any Abel integral in the inversion.
    shifts = (0.08-0.1im, 0.18-0.11im, 0.25-0.2im, 0.10-0.31im)
    inverse_error = return_error = 0.
    for (j, shift) in enumerate(shifts)
        U = U0 + shift
        v = near_corner(c,p,U0,U)
        x = project(c,v)
        @assert imag(x) > 0
        if j == 1
            println("Near the marked corner: U = ", U, ", x = ", x, ", L(U) = ", tile(U,T))
        end
        inverse_error = max(inverse_error,abs(cubic(x)-tile(U,T)))
        return_error = max(return_error,norm(FB._slit_abel(c,x;order=64)-v,Inf))
        locus_error = max(locus_error,FB._slit_locus_error(c.marks,v))
    end
    println("g = 3, T = $T, p = s = $p, q = r = 0")
    println("Ω = ",c.omega)
    println("period error = ",period_error)
    println("max Abel locus residual = ",locus_error)
    println("max |X(v(x))-x| over $(length(points)) inputs = ",projection_error)
    println("max |L(U(v(x)))-R(x)| = ",value_error)
    println("max |R(X(v(U)))-L(U)| over $(length(shifts)) inputs = ",inverse_error)
    println("max Abel round-trip error = ",return_error)
    @assert maximum((period_error, locus_error, projection_error, value_error,
                    inverse_error, return_error)) < 1e-10
end

main()
