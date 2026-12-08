# All plotted values are evaluated by Julia. The bundled Plotly renderer
# draws the same data on screen and when exporting a vector figure.
const _plot_direct = "#0a5b82"

# The specification consists of finite numeric arrays and trusted UI strings.
function _plot_json(x)
    if x === nothing
        return "null"
    elseif x isa AbstractString
        return "\"" * replace(x, "\\"=>"\\\\", "\""=>"\\\"", "\n"=>"\\n",
                              "\r"=>"\\r", "\t"=>"\\t", "<"=>"\\u003c") * "\""
    elseif x isa AbstractDict
        return "{" * join((_plot_json(k)*":"*_plot_json(v) for (k,v) in x), ",") * "}"
    elseif x isa AbstractArray || x isa Tuple
        return "[" * join(_plot_json.(x), ",") * "]"
    elseif x isa Bool || (x isa Real && isfinite(x))
        return string(x)
    end
    throw(ArgumentError("unsupported value in plot specification"))
end

function _direct_trace(x, y, name; sparse=false, arguments=nothing)
    argument_line = isnothing(arguments) ? "" : "t = %{customdata:.8g}<br>"
    trace = Dict("type"=>"scatter", "mode"=>sparse ? "markers" : "lines",
         "x"=>x, "y"=>y, "name"=>name,
         "marker"=>Dict("size"=>2.5,"color"=>_plot_direct),
         "line"=>Dict("color"=>_plot_direct,"width"=>2.4),
         "hovertemplate"=>"x = %{x:.8g}<br>$argument_line$name = %{y:.8g}<extra></extra>")
    isnothing(arguments) || (trace["customdata"] = arguments)
    trace
end

source_genus(::ZolotarevFourBands) = 1
source_genus(::PaperFilter) = 2
source_genus(::FilterModel) = 3
source_genus(::FoldedFourBands) = 4
source_genus(::Union{PickFourBands,CubicFourBands}) = 5

_plot_amplitude(model)=elliptic_constants(model.T)
_plot_counts(f::FilterModel) = (f.n,f.m1,f.m2-f.m1,f.n-f.m2)
_plot_target(model,b) = b==1 ? -1 : 1
_plot_description(f::FilterModel) = "Род 3 · уровни разрезов $(f.m1) и $(f.m2)"

function _plot_range(bounds, option)
    length(bounds) == 2 || throw(ArgumentError("$option needs two endpoints"))
    lo, hi = Float64.(bounds)
    isfinite(lo) && isfinite(hi) && lo < hi ||
        throw(ArgumentError("$option requires finite endpoints with MIN < MAX"))
    (lo,hi)
end

function _plot_segments(e, bands, xranges; logx=false)
    nband = length(e) ÷ 2
    if !isnothing(bands) && (isempty(bands) || !all(b -> b isa Integer && 1 <= b <= nband, bands))
        throw(ArgumentError("choose band numbers from 1 to $nband"))
    end
    windows = Tuple{Float64,Float64}[]
    for r in xranges
        push!(windows, _plot_range(r,"--xrange"))
    end
    # Clip windows in the displayed coordinate, keeping the original band numbering.
    edges = logx ? [t > 0 ? log10(t) : -Inf for t in e] : e
    if isempty(windows)
        lo = first(edges)
        if logx && !isfinite(lo)
            firstpos = findfirst(isfinite,edges)
            isnothing(firstpos) && throw(ArgumentError("no positive band endpoint; specify --xrange in log10 coordinates"))
            lo = max(edges[firstpos]-1,log10(nextfloat(0.0)))
        end
        push!(windows, (lo,last(edges)))
    end
    merged = empty(windows)
    for (left,right) in sort!(windows)
        if isempty(merged) || left > last(merged)[2]
            push!(merged, (left,right))
        else
            merged[end] = (last(merged)[1], max(last(merged)[2],right))
        end
    end

    segments = @NamedTuple{interval::Int,band::Int,left::Float64,right::Float64}[]
    for (lo,hi) in merged, i in 0:length(e)
        # Odd intervals are working bands. Even intervals include both exterior rays.
        band = isodd(i) ? (i+1)÷2 : 0
        !isnothing(bands) && band ∉ bands && continue
        left = i == 0 ? lo : max(lo,edges[i])
        right = i == length(e) ? hi : min(hi,edges[i+1])
        left < right && push!(segments, (;interval=i,band,left,right))
    end
    logx && isempty(segments) && throw(ArgumentError("no positive argument interval in this selection; --xrange uses x = log10(t)"))
    isempty(segments) && throw(ArgumentError("the x ranges do not overlap the selected bands on an interval"))
    segments
end

function _plot_nodes(left, right, samples)
    # Cosine spacing resolves the square-root coordinate at band ends.
    xs = [clamp(left+(right-left)*sinpi(j/(2*(samples-1)))^2,left,right) for j in 0:samples-1]
    xs[1], xs[end] = left, right
    xs
end

function _log_plot_arguments(xs, e, interval)
    lo = interval == 0 ? 0.0 : max(0.0,e[interval])
    hi = interval == length(e) ? Inf : e[interval+1]
    loglo, loghi = log10(lo), log10(hi)
    ts = map(xs) do x
        # A round trip through log10 can move an endpoint into the adjacent gap.
        x == loglo && return lo
        x == loghi && return hi
        clamp(exp10(x),lo,hi)
    end
    0 < first(ts) <= last(ts) < Inf ||
        throw(ArgumentError("10^x must be finite and positive in Float64; narrow --xrange"))
    ts
end

function _gap_value(model,t,cutoff)
    try
        y = real(evaluate(model,t).direct)
        isfinite(y) && abs(y) <= cutoff ? y : nothing
    catch err
        err isa DomainError || rethrow()
        nothing
    end
end

function _split_gap_poles!(model,xs,ts,ys,logx,cutoff)
    for i in length(ys):-1:2
        a, b = ys[i-1], ys[i]
        (isnothing(a) || isnothing(b)) && continue
        (signbit(a) != signbit(b) && max(abs(a),abs(b)) > cutoff) || continue
        # Probe a large sign change before joining the samples across a possible pole.
        t = ts[i-1]/2 + ts[i]/2
        mid = _gap_value(model,t,Inf)
        !isnothing(mid) && min(a,b) <= mid <= max(a,b) && continue
        insert!(xs,i,logx ? log10(t) : t)
        logx && insert!(ts,i,t)
        insert!(ys,i,nothing)
    end
end

function _figure(model; samples=241, bands=nothing, xranges=(), logx=false, yrange=nothing)
    samples >= 16 || throw(ArgumentError("at least 16 samples per band are required"))
    e = model.endpoints
    segments = _plot_segments(e,bands,xranges;logx)
    selected = !isnothing(bands) || !isempty(xranges)
    traces = Dict[]
    amplitude = _plot_amplitude(model)
    limit = 1.15 + 1.5*amplitude.mu
    ymin, ymax = -limit, limit
    if !isnothing(yrange)
        ymin, ymax = _plot_range(yrange,"--yrange")
    elseif selected && all(s -> s.band > 0, segments)
        target = _plot_target(model,first(segments).band)
        margin = 1.15*amplitude.mu
        if all(s -> _plot_target(model,s.band) == target, segments) && target-margin < target < target+margin
            ymin, ymax = target-margin, target+margin
        end
    end
    μtext = amplitude.mu>0 ? @sprintf("μ ≈ %.5g",amplitude.mu) : @sprintf("log μ ≈ %.5g",amplitude.log_mu)
    layout = Dict{String,Any}("paper_bgcolor"=>"#ffffff","plot_bgcolor"=>"#ffffff",
        "font"=>Dict("family"=>"DejaVu Sans, Arial, sans-serif","size"=>13,"color"=>"#253440"),
        "height"=>680,"margin"=>Dict("l"=>76,"r"=>32,"t"=>76,"b"=>62),
        "title"=>Dict("text"=>"Род $(source_genus(model)) · n = $(model.n) · $μtext","x"=>0.06,"y"=>0.98),
        "hovermode"=>"closest","showlegend"=>false)
    axis = Dict("showline"=>true,"linecolor"=>"#9aa5aa","gridcolor"=>"#e6e9e9",
                "zeroline"=>false,"ticks"=>"outside","ticklen"=>3,"automargin"=>true)
    name = logx ? "r(10ˣ)" : "r(x)"
    layout["xaxis"]=merge(axis,Dict("title"=>logx ? "x = log₁₀(t)" : "x","nticks"=>8))
    (selected || logx) && (layout["xaxis"]["range"] = [first(segments).left,last(segments).right])
    layout["yaxis"]=merge(axis,Dict("title"=>name,"range"=>[ymin,ymax],"nticks"=>7))
    counts = _plot_counts(model)
    for part in segments
        xs = _plot_nodes(part.left,part.right,samples)
        ts = logx ? _log_plot_arguments(xs,e,part.interval) : xs
        arguments = logx ? ts : nothing
        b = part.band
        if b == 0
            # With explicit limits let the renderer clip both ends of each branch.
            cutoff = isnothing(yrange) ? 1.4*limit : Inf
            ys = Union{Nothing,Float64}[_gap_value(model,t,cutoff) for t in ts]
            isnothing(yrange) || _split_gap_poles!(model,xs,ts,ys,logx,1.4*limit)
            trace = _direct_trace(xs,ys,name;arguments)
            trace["line"]["width"] = 1.4
            trace["opacity"] = 0.78
        else
            rows = [wall_values(model,t,b) for t in ts]
            tiles = counts[b]
            if (first(ts) != e[2b-1] || last(ts) != e[2b]) && hasproperty(first(rows),:height_tiles)
                tiles = abs(last(rows).height_tiles - first(rows).height_tiles)
            end
            trace = _direct_trace(xs,real.(getproperty.(rows,:direct)),name;arguments,sparse=tiles > (samples-1)÷8)
        end
        push!(traces,trace)
    end
    Dict("data"=>traces,"layout"=>layout)
end

"""Plot r(x), or r(10^x) with logx=true. xranges selects displayed x intervals and yrange=(min,max) sets the vertical limits."""
function plot_filter(path, model; samples=241, bands=nothing, xranges=(), logx=false, yrange=nothing)
    _write_plot_html(path,model,_figure(model;samples,bands,xranges,logx,yrange))
end

function _write_plot_html(path, model, figure)
    spec=_plot_json(figure)
    name=figure["layout"]["yaxis"]["title"]
    renderer=read(joinpath(@__DIR__, "../../vendor/plotly/plotly-basic.min.js"),String)
    c=_plot_amplitude(model)
    amplitude = c.mu>0 ? @sprintf("μ = %.6g",c.mu) : @sprintf("log μ = %.6g",c.log_mu)
    open(path,"w") do io
        print(io,"""<!doctype html><html lang="ru"><meta charset="utf-8">
        <meta name="viewport" content="width=device-width,initial-scale=1">
        <title>Фильтр · степень $(model.n)</title>
        <style>:root{color-scheme:light;background:#ffffff}body{margin:0;background:#ffffff;color:#253440;font:16px system-ui,sans-serif}
        main{max-width:1200px;margin:25px auto;padding:0 16px}h1{font-size:clamp(22px,3vw,34px);margin:0}
        p{margin:8px 0 16px}#chart{width:100%;min-width:680px}.panels{overflow-x:auto}</style>
        <main><h1>Фильтр степени $(model.n) · полосы: $(length(model.endpoints)÷2)</h1>
        <p> $(_plot_description(model)) · Im τ = $(@sprintf("%.7g",model.T)) · $amplitude</p>
        <div class="panels"><div id="chart" role="img" aria-label="График основной дроби $name"></div></div>
        <p>Выделите область для увеличения.</p></main>
        <script>""",renderer,"""</script><script id="figure" type="application/json">""",spec,
        """</script><script>const f=JSON.parse(document.getElementById('figure').textContent);
        Plotly.newPlot('chart',f.data,f.layout,{responsive:true,displaylogo:false,
        toImageButtonOptions:{format:'svg',filename:'four-band-filter'}});</script></html>""")
    end
    path
end
