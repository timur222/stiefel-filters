using CairoMakie
using Printf
include("../../src/two_bands/half_strip.jl")
using .TwoBandHalfStrip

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
    positional = String[]
    path = xrange = yrange = nothing
    logx = false
    i = 1
    while i <= length(args)
        arg = args[i]
        if arg == "--log-x"
            logx = true
        elseif arg == "--plot"
            i < length(args) || throw(ArgumentError("--plot needs a filename"))
            i += 1
            path = args[i]
        elseif arg in ("--xrange", "--yrange")
            i+2 <= length(args) || throw(ArgumentError("$arg needs two endpoints"))
            bounds = (parse(Float64,args[i+1]), parse(Float64,args[i+2]))
            all(isfinite,bounds) && bounds[1] < bounds[2] ||
                throw(ArgumentError("$arg needs finite MIN < MAX"))
            arg == "--xrange" ? (xrange = bounds) : (yrange = bounds)
            i += 2
        elseif startswith(arg, "--")
            throw(ArgumentError("unknown option $arg"))
        else
            push!(positional, arg)
        end
        i += 1
    end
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
    path = isnothing(path) ? joinpath(@__DIR__, "../../output/two-bands-n$n.png") : path
    lowercase(splitext(path)[2]) in (".png",".svg",".pdf") ||
        throw(ArgumentError("--plot needs a .png, .svg or .pdf filename"))
    (; n, stop=(a,b), pass=(c,d), weights, path=abspath(path), xrange,
       yrange=something(yrange,(-0.04,1.04)), logx)
end

function default_range(f, logx, knots)
    ends = [f.stop..., f.pass...]
    if logx
        positive = filter(>(0),ends)
        isempty(positive) && throw(ArgumentError("no positive band endpoint; supply --xrange in log10 coordinates"))
        lo, hi = extrema(log10.(positive))
        minimum(ends) <= 0 && (lo -= 1)
        pad = 0.1*max(1.0,hi-lo)
    else
        lo, hi = Float64.(extrema(first,knots))
        pad = 0.1*(hi-lo)
    end
    (lo-pad, hi+pad)
end

function curve_samples(f, xrange, yrange, logx, turning)
    lo, hi = xrange
    isfinite(hi-lo) && isfinite(yrange[2]-yrange[1]) ||
        throw(ArgumentError("the displayed range must have finite width"))
    if logx && !(0 < exp10(lo) <= exp10(hi) < Inf)
        throw(ArgumentError("10^x must be finite and positive throughout --xrange"))
    end
    value(x) = Float64(response(f,logx ? exp10(x) : x))
    knots = [(lo,value(lo)), (hi,value(hi))]
    for (t,y) in turning
        logx && t <= 0 && continue
        x = Float64(logx ? log10(t) : t)
        lo < x < hi && push!(knots, (x,Float64(y)))
    end
    sort!(knots; by=first)
    unique!(first,knots)
    points = [first(knots)]
    # Between consecutive knots R is monotone. Subdivide until the visible
    # vertical variation is small or the entire piece fits within one pixel.
    function sample(x0,y0,x1,y1)
        xm = x0 + (x1-x0)/2
        dy = abs(clamp(y1,yrange...) - clamp(y0,yrange...))
        if dy <= (yrange[2]-yrange[1])/320 || x1-x0 <= (hi-lo)/2400 || !(x0 < xm < x1)
            push!(points,(x1,y1))
        else
            ym = value(xm)
            sample(x0,y0,xm,ym)
            sample(xm,ym,x1,y1)
        end
    end
    for i in 2:length(knots)
        sample(knots[i-1]..., knots[i]...)
    end
    points
end

function draw_filter(f, opts)
    turning = turning_points(f)
    xr = isnothing(opts.xrange) ? default_range(f, opts.logx, turning) : opts.xrange
    points = curve_samples(f, xr, opts.yrange, opts.logx, turning)
    fig = Figure(size=(1100,580), backgroundcolor=:white, fontsize=17)
    ax = Axis(fig[1,1], xlabel=opts.logx ? "x = log₁₀(t)" : "x",
              ylabel=opts.logx ? "R(10ˣ)" : "R(x)", backgroundcolor=:white)
    for (band, target, color, label) in ((f.stop,0,"#a74e26","E₀ · цель 0"),
                                         (f.pass,1,"#208275","E₁ · цель 1"))
        a, b = band
        if opts.logx
            b > 0 || continue
            a, b = a > 0 ? log10(a) : -Inf, log10(b)
        end
        left, right = max(a,xr[1]), min(b,xr[2])
        left < right || continue
        lines!(ax,[left,right],[target,target]; color, linestyle=:dash, linewidth=2, label)
        ends = filter(x -> xr[1] <= x <= xr[2], [a,b])
        scatter!(ax, ends, fill(target,length(ends)); color, markersize=6)
    end
    lines!(ax, first.(points), last.(points); color="#193e68", linewidth=2.3, label="R")
    xlims!(ax, xr...)
    ylims!(ax, opts.yrange...)
    Legend(fig[2,1], ax; orientation=:horizontal, framevisible=false)
    rowgap!(fig.layout, 3)
    dir = mkpath(dirname(opts.path))
    mktempdir(dir) do tmp
        image = joinpath(tmp,"curve"*lowercase(splitext(opts.path)[2]))
        save(image, fig)
        mv(image,opts.path; force=true)
    end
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
