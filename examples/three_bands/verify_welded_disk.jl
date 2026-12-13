# The algebraic reference and both seam parametrizations are derived in
# docs/three_bands/welded-polygon-to-disk.pdf, section 10.
include(joinpath(@__DIR__, "../../src/three_bands/forward_half_strip.jl"))
using .ForwardHalfStrip
using Printf

disk(z) = (z - im) / (z + im)

function seam_difference(f, side, t)
    left = side == :left
    rect = left ? f.left : f.right
    v = ForwardHalfStrip.rectangle_edge(t - 1, rect.level, rect.width)
    from_rectangle = rectangle_point(f, side, 0, v, 0).z
    from_strip = left ? central_point(f, acosh(t), f.k - 1, 1).z :
                        central_point(f, acosh(t), 0, 0).z
    abs(disk(from_strip) - disk(from_rectangle))
end

function verify_seam_values(f)
    for t in (1.5, 3.0, 6.5)
        right = sqrt((5 + t + im * sqrt((t - 1) * (7 - t))) / 4)
        left = -conj(right)
        @assert abs(disk(central_point(f, acosh(t), 0, 0).z) - disk(right)) < 1e-12
        @assert abs(disk(central_point(f, acosh(t), f.k - 1, 1).z) - disk(left)) < 1e-12
    end
end

function verify()
    y = sqrt((sqrt(10.0) - 1) / 2)
    reference = (y - 1) / (y + 1)
    @printf("Phi exact = %.16g\n", reference)
    println(" p    |Phi(w*) - exact|       left seam        right seam")
    for p in (4, 8, 16, 24)
        f = forward_welding(1, 2, 1; levels=(8., 10.), seams=(7., 7.), order=p)
        value = disk(central_point(f, 2asinh(1.0), 1, 0).z)
        errors = (abs(value - reference), seam_difference(f, :left, 3.),
                  seam_difference(f, :right, 3.))
        @printf("%2d    %16.6e    %13.6e    %13.6e\n", p, errors...)
        if p == 24
            @assert maximum(errors) < 1e-12
            verify_seam_values(f)
        end
    end
end

verify()
