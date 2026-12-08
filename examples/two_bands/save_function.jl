using Printf
include("../../src/two_bands/half_strip.jl")
using .TwoBandHalfStrip
include("../half_strip_plot.jl")

const usage = """
    julia --project=. examples/two_bands/save_function.jl [n [a b c d [w0 w1]]] [options]

    n is the exact even degree. Targets are 0 on [a,b] and 1 on [c,d].
    Without endpoints, use the bands and weights (3,1) from the PDF. Default n = 4.
    Custom bands have equal weights unless w0 and w1 are given.
    --plot FILE         Save PNG, SVG or PDF (default: output/two-bands-nN.png)
    --xrange MIN MAX    Horizontal limits in displayed coordinates
    --yrange MIN MAX    Vertical limits (default: -0.04 1.04)
    --log-x             Plot R(10^x)
    """

function options(args)
    flags = half_strip_arguments(args)
    positional = flags.positional
    length(positional) in (0,1,5,7) || throw(ArgumentError(usage))
    n = isempty(positional) ? 4 : parse(Int,first(positional))
    if length(positional) >= 5
        a, b, c, d = parse.(Float64,positional[2:5])
        weights = length(positional) == 7 ? Tuple(parse.(Float64,positional[6:7])) : (1.0,1.0)
    else
        a, b = -2+sqrt(3), 6-sqrt(35)
        c, d = 3-2sqrt(2), 3+2sqrt(2)
        weights = (3.0,1.0)
    end
    plot = plot_options(flags,joinpath(@__DIR__, "../../output/two-bands-n$n.png"))
    (; n, stop=(a,b), pass=(c,d), weights, plot...)
end

function draw_filter(f::TwoBandHalfStrip.TwoBandFilter, opts)
    targets = ((f.stop,0,"#a74e26","E₀ · цель 0"), (f.pass,1,"#208275","E₁ · цель 1"))
    draw_filter(f,opts,targets)
end

if abspath(PROGRAM_FILE) == @__FILE__
    if "--help" in ARGS || "-h" in ARGS
        print(usage)
    else
        try
            opts = options(ARGS)
            f = two_band_filter(opts.n, opts.stop, opts.pass; weights=opts.weights)
            draw_filter(f, opts)
            println("Степени числителя и знаменателя: ", 2length(f.nodes), ", ", f.degree)
            @printf("Взвешенная ошибка ≈ %.12g\n", f.error_upper)
            println(opts.path)
        catch err
            err isa InterruptException && rethrow()
            println(stderr, sprint(showerror,err))
            exit(1)
        end
    end
end
