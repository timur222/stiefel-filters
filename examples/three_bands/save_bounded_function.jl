using Printf
include("../../src/three_bands/bounded_half_strip.jl")
using .ThreeBandHalfStrip
include("../half_strip_plot.jl")

const bounded_usage = """
    julia --project=. examples/three_bands/save_bounded_function.jl [n [a b c d e f [wL wC wR]]] [options]

    The three ordered intervals [a,b], [c,d], [e,f] have targets 0, 1, 0.
    n is the exact even denominator degree. With no arguments, use the exact
    degree-8 example (weights 11, 1, 17). Custom intervals default to equal weights.
    --plot FILE         Save PNG, SVG or PDF (default: output/three-bands-010-nN.png)
    --xrange MIN MAX    Horizontal limits in displayed coordinates
    --yrange MIN MAX    Vertical limits (default: -0.04 1.04)
    --log-x             Plot R(10^x)
    """

function bounded_options(args)
    flags = half_strip_arguments(args)
    argv = flags.positional
    length(argv) in (0,1,7,10) || throw(ArgumentError(bounded_usage))
    n = isempty(argv) ? 8 : parse(Int,first(argv))
    if length(argv) >= 7
        a,b,c,d,e,f = parse.(Float64,argv[2:7])
        weights = length(argv)==10 ? Tuple(parse.(Float64,argv[8:10])) : (1,1,1)
    else
        # |S| = 8 on the left endpoints and 10 on the right endpoints.
        a,b = -sqrt((13-sqrt(7))/8), -sqrt((3sqrt(15)-3)/8)
        c,d = -1.0,1.0
        e,f = sqrt((sqrt(187)-5)/8), sqrt((15-3sqrt(3))/8)
        weights = (11,1,17)
    end
    plot = plot_options(flags,joinpath(@__DIR__,"../../output/three-bands-010-n$n.png"))
    (; n, bands=((a,b),(c,d),(e,f)), weights, plot...)
end

if abspath(PROGRAM_FILE) == @__FILE__
    if "--help" in ARGS || "-h" in ARGS
        print(bounded_usage)
    else
        try
            opts = bounded_options(ARGS)
            filter = three_band_filter(opts.n,opts.bands...; weights=opts.weights)
            left, center, right = opts.bands
            targets = ((left,0,"#a74e26","E₋ · цель 0"),
                       (center,1,"#208275","E₁ · цель 1"),
                       (right,0,"#935080","E₊ · цель 0"))
            draw_filter(filter,opts,targets; fit_to_bands=true)
            ml, mr = count(<(0),filter.nodes), count(>(0),filter.nodes)
            println("Степени числителя и знаменателя: ", 2*(ml+mr), ", ", filter.degree)
            println("Плиток слева и справа: ",ml,", ",mr,
                    ". Высота полуленты в единицах π: ",filter.k+count(iszero,filter.nodes))
            @printf("Взвешенная ошибка ≈ %.12g\n", filter.error_upper)
            println(opts.path)
        catch err
            err isa InterruptException && rethrow()
            println(stderr, sprint(showerror,err))
            exit(1)
        end
    end
end
