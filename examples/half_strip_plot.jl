using CairoMakie

function half_strip_arguments(args)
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
    (; positional, path, xrange, yrange=something(yrange,(-0.04,1.04)), logx)
end

function plot_options(flags, default_path)
    path = something(flags.path,default_path)
    lowercase(splitext(path)[2]) in (".png",".svg",".pdf") ||
        throw(ArgumentError("--plot needs a .png, .svg or .pdf filename"))
    (; path=abspath(path), flags.xrange, flags.yrange, flags.logx)
end

function default_range(targets, logx, knots, fit_to_bands)
    ends = [x for (band,_,_,_) in targets for x in band]
    if logx
        positive = filter(>(0),ends)
        isempty(positive) && throw(ArgumentError("no positive band endpoint; supply --xrange in log10 coordinates"))
        lo, hi = extrema(log10.(positive))
        minimum(ends) <= 0 && (lo -= 1)
        pad = 0.1*max(1.0,hi-lo)
    else
        lo, hi = fit_to_bands ? extrema(ends) : Float64.(extrema(first,knots))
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

function draw_filter(f, opts, targets; fit_to_bands=false)
    turning = turning_points(f)
    xr = isnothing(opts.xrange) ? default_range(targets, opts.logx, turning, fit_to_bands) : opts.xrange
    points = curve_samples(f, xr, opts.yrange, opts.logx, turning)
    fig = Figure(size=(1100,580), backgroundcolor=:white, fontsize=17)
    ax = Axis(fig[1,1], xlabel=opts.logx ? "x = log₁₀(t)" : "x",
              ylabel=opts.logx ? "R(10ˣ)" : "R(x)", backgroundcolor=:white)
    for (band, target, color, label) in targets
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
