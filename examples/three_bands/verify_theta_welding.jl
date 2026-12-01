# Verify the Jacobi kernel and Fredholm determinants in explicit-weighted-theta.pdf.
module ContactProduct
include("explicit_weighted.jl")
end
using .ContactProduct.StiefelFourBands
using LinearAlgebra, Printf

# Log of θ₁(v)/(2q^(1/4) sin(v) θ₄(v)), v=πt/2, by the Jacobi products.
# The extension to t=0 is regular. For large L the nome may round to zero.
function log_theta_ratio(t, q)
    odd_power = q
    sine2 = sinpi(t/2)^2
    cosine = cospi(t)
    total = 0.0
    while odd_power > eps(Float64)*(1-q^2)/8
        even_power = q*odd_power
        denominator = (1-odd_power)^2 + 4*odd_power*sine2
        difference = (even_power-odd_power)*(even_power+odd_power-2*cosine)
        total += log1p(difference/denominator)
        odd_power *= q^2
    end
    total
end

# Only the block geometry and seam transition enter the matrix.
function jacobi_moments(f, p, nodes)
    f.bi == 2 || throw(ArgumentError("the example uses the parameter on the edge of B2"))
    s = ((1:nodes) .- 0.5)./nodes
    edges = [StiefelFourBands._weld_edge(f.blocks[2], f.blocks[1], f.trans, x) for x in s]
    h, dh = first.(edges), last.(edges)
    q1, q2 = exp.((-2π) .* f.h)
    regular = Matrix{Float64}(undef, nodes, nodes)
    for k in eachindex(s), j in 1:k
        divided_difference = if j == k
            sinpi(h[j])*dh[j]/sinpi(s[j])
        else
            (sinpi((h[j]+h[k])/2)*sinpi((h[j]-h[k])/2)) /
                (sinpi((s[j]+s[k])/2)*sinpi((s[j]-s[k])/2))
        end
        correction = log_theta_ratio(h[j]-h[k], q1) + log_theta_ratio(h[j]+h[k], q1) +
                     log_theta_ratio(s[j]-s[k], q2) + log_theta_ratio(s[j]+s[k], q2)
        regular[j,k] = regular[k,j] = -(log(divided_difference)+correction)/π
    end
    basis = [cospi(m*x) for m in 0:p, x in s]
    moments = basis*regular*transpose(basis)/nodes^2
    for m in 1:p
        moments[m+1,m+1] += 1/(π*m)
    end
    moments
end

# Finite sections of det([a₀ aᵀD^(-1/2); b I+C])/det(I+C).
function bordered_ratio(block, b, scale, a0, a)
    row = transpose(scale .* a) # complex linear, including for nonreal zeta
    det([a0 row; b block])/det(block)
end

# sin(πkζ)/(πk cosh(πkL)) in block 2, using distance d to the seam.
# Complex conjugation gives the mode at the conjugate point in block 1.
function chart_mode(k, x, d, L)
    u = π*k
    return (cispi(k*x)*exp(-u*d) - cispi(-k*x)*exp(-u*(2*L-d))) /
        (im*u*(1+exp(-2u*L)))
end

function check_rational_values(f, block, b, scale, modulus)
    reference = ContactProduct.explicit_weighted(f.n, f.m; phase=f.offset)
    outer = StiefelFourBands._weld_outer(modulus)
    x, d = 0.38, 0.25
    nodes, weights = StiefelFourBands._gauss(200)
    s = (nodes .+ 1)./2
    eta = [first(StiefelFourBands._weld_edge(f.blocks[2], f.blocks[1], f.trans, t)) for t in s]
    for j in (1, 2)
        L = f.h[j]
        direction = j == 1 ? 1 : -1
        zeta = complex(x, direction*(L-d))
        if j == 1
            modes = 1:ceil(Int, 42/(π*d))
            values = [sum(2*conj(chart_mode(k, x, d, L))*cospi(k*t) for k in modes) for t in eta]
            row = [sum(weights .* values .* cospi.(k .* s))/2 for k in 0:length(scale)]
        else
            row = [0im; [chart_mode(k, x, d, L) for k in eachindex(scale)]]
        end
        w = zeta + (j == 1 ? 0im : im*modulus) + bordered_ratio(block, b, scale, row[1], row[2:end])
        z = outer.q * StiefelFourBands.elliptic_value(2*w-1, 2*modulus)
        tile = f.blocks[j]
        s_tile = 2*complex(x,-direction*d)-1
        v = (1-tile.delta)*StiefelFourBands.elliptic_value(s_tile, tile.T)
        P = tile.edge
        value = (P[1,1]*v+P[1,2])/(P[2,1]*v+P[2,2])
        err = abs(ContactProduct.explicit_value(reference,z)-value)
        @assert err < 1e-10
        @printf("    R cross-check: n=%d block=%d discrepancy=%.2e\n", f.n, j, err)
    end
end

function verify_theta_welding(n, m, p, nodes)
    f = StiefelFourBands.welded_threebands(n, m, 0.1; second_weight=1.0, third_weight=0.5, order=p)
    T = jacobi_moments(f, p, nodes)
    scale = sqrt.(π .* (1:p))
    block = Diagonal(scale)*T[2:end,2:end]*Diagonal(scale)
    b = scale .* T[2:end,1]
    excess = bordered_ratio(block, b, scale, T[1,1], T[1,2:end])
    coeff = -scale .* (Symmetric(block) \ b)
    # Test the chart S₂ at ζ=0.5+i(d-L₂), evaluated relative to the seam
    # to retain the O(1) terms even for a million tiles.
    d = min(0.25, f.h[2]/2)
    a = [chart_mode(k, 0.5, d, f.h[2]) for k in 1:p]
    chart_correction = bordered_ratio(block, b, scale, 0.0im, a)
    coeff_error = norm(coeff-f.coeff, Inf)
    excess_error = abs(excess-f.excess)
    chart_error = abs(chart_correction-sum(a .* f.coeff))
    @assert max(coeff_error, excess_error, chart_error) < 1e-10
    @printf("%9d  %3d  %3d  %.2e  %.2e  %.2e\n", n, p, nodes, coeff_error, excess_error, chart_error)
    if n in (4,20)
        check_rational_values(f, block, b, scale, sum(f.h)+excess)
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    println("        n    p    N  max|Δc|   |Δexcess|  |Δchart correction|")
    for n in (4, 20, 1000, 1_000_000)
        verify_theta_welding(n, n÷2, 28, 84)
    end
end
