# Exact arithmetic for docs/four_bands/polygon-lift.md.
# Run from the repository root with julia --project=. tools/diagnostics/check_polygon_lift.jl
using LinearAlgebra

function check_polygon_lift()
    # x = u/102. The columns are in the polynomial basis 1, u, u^2, u^3.
    nodes = [-163, -151, -136, -102, -35, 54, 102, 131, 149, 153]
    bands = [1, 1, 2, 2, 2, 3, 3, 3, 4, 4]
    target = [1, -1, 1, -1]
    F(x) = 3//10 + 2*(x^2-3)/(5*x*(x^2-2))
    for (u, band) in zip(nodes, bands)
        x = big(u)//102
        @assert sign(x) == (band <= 2 ? -1 : 1)
        @assert (x^2 > 2) == (band in (1, 4))
        @assert abs(F(x) - target[band]) <= 1//2
    end
    println("10 sample points are on their prescribed intervals.")

    # For A/B admissible, each row dotted with the eight coefficients is >= 0.
    # Row numbers are one-based. Odd rows have e=+1 and even rows e=-1.
    selections = [
        [1, 2, 4, 5, 10, 11, 12, 14, 18],
        [2, 3, 6, 7, 8, 10, 12, 13, 18],
        [1, 2, 6, 7, 10, 11, 16, 17, 20],
    ]
    for (gap, selected) in enumerate(selections)
        rows = zeros(BigInt, 20, 8)
        for (j, (u, band)) in enumerate(zip(nodes, bands))
            d = band <= gap ? 1 : -1
            sigma = target[band]
            z = big(u) .^ (0:3)
            for e in (1, -1)
                row = e == 1 ? 2*j - 1 : 2*j
                rows[row, 1:4] .= (2*e*d) .* z
                rows[row, 5:8] .= ((1 - 2*e*sigma)*d) .* z
            end
        end
        M = rows[selected, :]
        # Rational{BigInt} forces exact determinants. Nonzero maximal minors
        # also prove column rank 8, so M*v = 0 implies v = 0.
        w = [(-1)^(i-1)*det(Rational{BigInt}.(M[1:9 .!= i, :])) for i in 1:9]
        @assert all(>(0), w) || all(<(0), w)
        @assert all(iszero, transpose(M)*w)
        println("Gap ", gap, "  ", join(v > 0 ? "+" : "-" for v in w))
    end

    # Discriminant of (3-10t)x^3 + 4x^2 + (20t-6)x - 12.
    # Check the quartic factorization identically by evaluation at five points.
    function discriminant(t)
        a, b, c, d = 3 - 10*t, 4, 20*t - 6, -12
        b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d
    end
    for t in -2:2
        @assert discriminant(t) ==
            32*(10*t + 5)*(10*t - 11)*((10*t - 3)^2 - 3//2)
    end
    @assert discriminant(1//2) == -300*2^4
    @assert discriminant(1) == -22800
    @assert discriminant(3//4) == -26250
    println("Discriminant identity verified.")
end

check_polygon_lift()
