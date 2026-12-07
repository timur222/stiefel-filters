# All plotted values are evaluated by Julia. The bundled Plotly renderer
# draws the same data on screen and when exporting a vector figure.
const _plot_direct = "#0a5b82"
const _plot_reciprocal = "#ae481f"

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

function _trace(x, y, reciprocal, axis, showlegend, sparse)
    name = reciprocal ? "Обратная r*" : "Основная r"
    suffix = axis==1 ? "" : string(axis)
    Dict("type"=>"scatter", "mode"=>sparse ? "markers" : "lines",
         "marker"=>Dict("size"=>2.5), "x"=>x, "y"=>y,
         "xaxis"=>"x"*suffix, "yaxis"=>"y"*suffix, "name"=>name,
         "legendgroup"=>name, "showlegend"=>showlegend,
         "line"=>Dict("color"=>reciprocal ? _plot_reciprocal : _plot_direct,
                      "width"=>2.4, "dash"=>reciprocal ? "dot" : "solid"),
         "hovertemplate"=>"x = %{x:.8g}<br>%{y:.8g}<extra>"*name*"</extra>")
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
    visible = sort!(unique([s.band for s in segments if s.band > 0]))
    selected = !isnothing(bands) || !isempty(xranges)
    traces, shapes, annotations = Dict[], Dict[], Dict[]
    amplitude = _plot_amplitude(model)
    limit = 1.15 + 1.5*amplitude.mu
    yrange = [-limit,limit]
    if selected && all(s -> s.band > 0, segments)
        target = _plot_target(model,first(visible))
        margin = 1.15*amplitude.mu
        if all(b -> _plot_target(model,b) == target, visible) && target-margin < target < target+margin
            yrange = [target-margin,target+margin]
        end
    end
    μtext = amplitude.mu>0 ? @sprintf("μ ≈ %.5g",amplitude.mu) : @sprintf("log μ ≈ %.5g",amplitude.log_mu)
    layout = Dict{String,Any}("paper_bgcolor"=>"#fcfbf8","plot_bgcolor"=>"#ffffff",
        "font"=>Dict("family"=>"DejaVu Sans, Arial, sans-serif","size"=>13,"color"=>"#253440"),
        "height"=>680,"margin"=>Dict("l"=>76,"r"=>32,"t"=>76,"b"=>62),
        "legend"=>Dict("orientation"=>"h","x"=>1,"xanchor"=>"right","y"=>1.15),
        "title"=>Dict("text"=>"Род $(source_genus(model)) · n = $(model.n) · $μtext","x"=>0.06,"y"=>0.98),
        "hovermode"=>"closest","shapes"=>shapes,"annotations"=>annotations)
    axis = Dict("showline"=>true,"linecolor"=>"#9aa5aa","gridcolor"=>"#e6e9e9",
                "zeroline"=>false,"ticks"=>"outside","ticklen"=>3,"automargin"=>true)
    layout["xaxis"]=merge(axis,Dict("domain"=>[0,1],"anchor"=>"y","title"=>"x","nticks"=>8))
    selected && (layout["xaxis"]["range"] = [first(segments).left,last(segments).right])
    layout["yaxis"]=merge(axis,Dict("domain"=>[isempty(visible) ? 0.0 : .54,1],"anchor"=>"x","title"=>"Значение дроби","range"=>yrange,"nticks"=>7))
    counts = _plot_counts(model)
    for (panel,b) in enumerate(visible)
        parts = filter(s -> s.band == b, segments)
        width = (1-.06*(length(visible)-1))/length(visible)
        left = (panel-1)*(width+.06)
        title = b==1 ? "Подавление" : "Пропускание $(b-1)"
        selected && (title = "E$b · $title")
        push!(annotations, Dict("text"=>title,"xref"=>"paper","yref"=>"paper",
              "x"=>left+width/2,"y"=>.35,"xanchor"=>"center","showarrow"=>false))
        k = string(panel+1)
        bounds = [first(parts).left,last(parts).right]
        labels = [@sprintf("%.5g",v) for v in bounds]
        labels[1] == labels[2] && (labels = string.(bounds))
        layout["xaxis"*k]=merge(axis,Dict("domain"=>[left,left+width],"anchor"=>"y"*k,
            "tickvals"=>bounds,"ticktext"=>labels))
        selected && (layout["xaxis"*k]["range"] = bounds)
        layout["yaxis"*k]=merge(axis,Dict("domain"=>[.02,.29],"anchor"=>"x"*k,
            "range"=>[-1.12,1.12],"tickvals"=>[-1,0,1],"showticklabels"=>panel==1))
        target = _plot_target(model,b)
        for part in parts
            a,z = part.left,part.right
            x = _plot_nodes(a,z,samples)
            rows = [wall_values(model,t,b) for t in x]
            tiles = counts[b]
            if (a != e[2b-1] || z != e[2b]) && hasproperty(first(rows),:height_tiles)
                tiles = abs(last(rows).height_tiles - first(rows).height_tiles)
            end
            sparse = tiles > (samples-1)÷8
            push!(shapes,Dict("type"=>"rect","xref"=>"x","yref"=>"paper",
                  "x0"=>a,"x1"=>z,"y0"=>.54,"y1"=>1,"fillcolor"=>b==1 ? "#eef1f5" : "#e3efe9",
                  "layer"=>"below","line"=>Dict("width"=>0)))
            push!(shapes,Dict("type"=>"line","x0"=>a,"x1"=>z,"y0"=>target,"y1"=>target,
                       "layer"=>"below","line"=>Dict("color"=>"#818885","dash"=>"dash","width"=>1)))
            showlegend = isempty(traces)
            for reciprocal in (false,true)
                v = reciprocal ? :reciprocal : :direct
                err = reciprocal ? :reciprocal_ripple : :ripple
                push!(traces,_trace(x,real.(getproperty.(rows,v)),reciprocal,1,showlegend,sparse))
                push!(traces,_trace(x,getproperty.(rows,err),reciprocal,panel+1,false,sparse))
            end
        end
    end
    # Omit values beyond the viewport at real poles so the plot does not
    # connect the two sides of an asymptote.
    for part in segments
        part.band == 0 || continue
        xs = _plot_nodes(part.left,part.right,samples)
        showlegend = isempty(traces)
        rows=map(xs) do x
            try
                evaluate(model,x)
            catch err
                err isa DomainError || rethrow()
                nothing
            end
        end
        for reciprocal in (false,true)
            key=reciprocal ? :reciprocal : :direct
            ys=map(rows) do row
                row===nothing && return nothing
                v=real(getproperty(row,key))
                abs(v)<=1.4*limit ? v : nothing
            end
            trace=_trace(xs,ys,reciprocal,1,showlegend,false)
            trace["line"]["width"]=1.4
            trace["opacity"]=0.78
            push!(traces,trace)
        end
    end
    isempty(visible) || push!(annotations,Dict("text"=>"Ошибка относительно цели, в единицах μ",
        "xref"=>"paper","yref"=>"paper","x"=>0,"y"=>.411,"xanchor"=>"left","showarrow"=>false))
    Dict("data"=>traces,"layout"=>layout)
end

"""Write an offline HTML plot. Select working bands by number or x ranges by endpoint pairs."""
function plot_filter(path, model; samples=241, bands=nothing, xranges=())
    _write_plot_html(path,model,_figure(model;samples,bands,xranges))
end

function _write_plot_html(path, model, figure)
    spec=_plot_json(figure)
    has_panels = haskey(figure["layout"],"xaxis2")
    caption = has_panels ? "Цветом отмечены рабочие полосы. На отдельных осях показана ошибка в единицах μ. Для полос с плотными колебаниями показаны отсчёты. " : ""
    chart_label = has_panels ? "Две дроби и их нормированные ошибки на рабочих полосах" : "Две дроби на выбранных отрезках"
    renderer=read(joinpath(@__DIR__, "../../vendor/plotly/plotly-basic.min.js"),String)
    c=_plot_amplitude(model)
    amplitude = c.mu>0 ? @sprintf("μ = %.6g",c.mu) : @sprintf("log μ = %.6g",c.log_mu)
    open(path,"w") do io
        print(io,"""<!doctype html><html lang="ru"><meta charset="utf-8">
        <meta name="viewport" content="width=device-width,initial-scale=1">
        <title>Фильтр · степень $(model.n)</title>
        <style>body{margin:0;background:#fcfbf8;color:#253440;font:16px system-ui,sans-serif}
        main{max-width:1200px;margin:25px auto;padding:0 16px}h1{font-size:clamp(22px,3vw,34px);margin:0}
        p{margin:8px 0 16px}#chart{width:100%;min-width:680px}.panels{overflow-x:auto}</style>
        <main><h1>Фильтр степени $(model.n) · полосы: $(length(model.endpoints)÷2)</h1>
        <p> $(_plot_description(model)) · Im τ = $(@sprintf("%.7g",model.T)) · $amplitude</p>
        <div class="panels"><div id="chart" role="img" aria-label="$chart_label"></div></div>
        <p>$(caption)Выделите область для увеличения.</p></main>
        <script>""",renderer,"""</script><script id="figure" type="application/json">""",spec,
        """</script><script>const f=JSON.parse(document.getElementById('figure').textContent);
        Plotly.newPlot('chart',f.data,f.layout,{responsive:true,displaylogo:false,
        toImageButtonOptions:{format:'svg',filename:'four-band-filter'}});</script></html>""")
    end
    path
end
