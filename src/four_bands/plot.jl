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

function _direct_trace(x, y; sparse=false)
    Dict("type"=>"scatter", "mode"=>sparse ? "markers" : "lines",
         "x"=>x, "y"=>y, "name"=>"r(x)",
         "marker"=>Dict("size"=>2.5,"color"=>_plot_direct),
         "line"=>Dict("color"=>_plot_direct,"width"=>2.4),
         "hovertemplate"=>"x = %{x:.8g}<br>r(x) = %{y:.8g}<extra></extra>")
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

function _plot_segments(e, bands, xranges)
    nband = length(e) ÷ 2
    if !isnothing(bands) && (isempty(bands) || !all(b -> b isa Integer && 1 <= b <= nband, bands))
        throw(ArgumentError("choose band numbers from 1 to $nband"))
    end
    windows = Tuple{Float64,Float64}[]
    for r in xranges
        length(r) == 2 || throw(ArgumentError("an x range needs two endpoints"))
        left, right = Float64.(r)
        isfinite(left) && isfinite(right) && left < right ||
            throw(ArgumentError("an x range must have finite endpoints with LEFT < RIGHT"))
        push!(windows, (left,right))
    end
    isempty(windows) && push!(windows, (first(e),last(e)))
    merged = empty(windows)
    for (left,right) in sort!(windows)
        if isempty(merged) || left > last(merged)[2]
            push!(merged, (left,right))
        else
            merged[end] = (last(merged)[1], max(last(merged)[2],right))
        end
    end

    segments = @NamedTuple{band::Int,left::Float64,right::Float64}[]
    for (lo,hi) in merged, i in 0:length(e)
        # Odd intervals are working bands. Even intervals include both exterior rays.
        band = isodd(i) ? (i+1)÷2 : 0
        !isnothing(bands) && band ∉ bands && continue
        left = i == 0 ? lo : max(lo,e[i])
        right = i == length(e) ? hi : min(hi,e[i+1])
        left < right && push!(segments, (;band,left,right))
    end
    isempty(segments) && throw(ArgumentError("the x ranges do not overlap the selected bands on an interval"))
    segments
end

function _plot_nodes(left, right, samples)
    # Cosine spacing resolves the square-root coordinate at band ends.
    xs = [clamp(left+(right-left)*sinpi(j/(2*(samples-1)))^2,left,right) for j in 0:samples-1]
    xs[1], xs[end] = left, right
    xs
end

function _figure(model; samples=241, bands=nothing, xranges=())
    samples >= 16 || throw(ArgumentError("at least 16 samples per band are required"))
    e = model.endpoints
    segments = _plot_segments(e,bands,xranges)
    selected = !isnothing(bands) || !isempty(xranges)
    traces = Dict[]
    amplitude = _plot_amplitude(model)
    limit = 1.15 + 1.5*amplitude.mu
    yrange = [-limit,limit]
    if selected && all(s -> s.band > 0, segments)
        target = _plot_target(model,first(segments).band)
        margin = 1.15*amplitude.mu
        if all(s -> _plot_target(model,s.band) == target, segments) && target-margin < target < target+margin
            yrange = [target-margin,target+margin]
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
    layout["xaxis"]=merge(axis,Dict("title"=>"x","nticks"=>8))
    selected && (layout["xaxis"]["range"] = [first(segments).left,last(segments).right])
    layout["yaxis"]=merge(axis,Dict("title"=>"r(x)","range"=>yrange,"nticks"=>7))
    counts = _plot_counts(model)
    for part in segments
        xs = _plot_nodes(part.left,part.right,samples)
        b = part.band
        if b == 0
            # Break the curve where a pole or an off-screen value interrupts a gap.
            ys = map(xs) do x
                try
                    y = real(evaluate(model,x).direct)
                    abs(y) <= 1.4*limit ? y : nothing
                catch err
                    err isa DomainError || rethrow()
                    nothing
                end
            end
            trace = _direct_trace(xs,ys)
            trace["line"]["width"] = 1.4
            trace["opacity"] = 0.78
        else
            rows = [wall_values(model,x,b) for x in xs]
            tiles = counts[b]
            if (part.left != e[2b-1] || part.right != e[2b]) && hasproperty(first(rows),:height_tiles)
                tiles = abs(last(rows).height_tiles - first(rows).height_tiles)
            end
            trace = _direct_trace(xs,real.(getproperty.(rows,:direct));sparse=tiles > (samples-1)÷8)
        end
        push!(traces,trace)
    end
    Dict("data"=>traces,"layout"=>layout)
end

"""Plot r(x) on one white panel in offline HTML. Select bands by number or x ranges by endpoint pairs."""
function plot_filter(path, model; samples=241, bands=nothing, xranges=())
    _write_plot_html(path,model,_figure(model;samples,bands,xranges))
end

function _write_plot_html(path, model, figure)
    spec=_plot_json(figure)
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
        <div class="panels"><div id="chart" role="img" aria-label="График основной дроби r(x)"></div></div>
        <p>Выделите область для увеличения.</p></main>
        <script>""",renderer,"""</script><script id="figure" type="application/json">""",spec,
        """</script><script>const f=JSON.parse(document.getElementById('figure').textContent);
        Plotly.newPlot('chart',f.data,f.layout,{responsive:true,displaylogo:false,
        toImageButtonOptions:{format:'svg',filename:'four-band-filter'}});</script></html>""")
    end
    path
end
