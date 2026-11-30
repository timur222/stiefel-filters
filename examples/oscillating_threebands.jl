include("../src/four_bands/StiefelFourBands.jl")
using .StiefelFourBands
using Printf

include("three_bands/arguments.jl")
args, options = threeband_arguments(ARGS)
n = isempty(args) ? 16 : parse(Int, args[1])
epsilon = length(args) < 2 ? 0.1 : parse(Float64, args[2])
weights = length(args) <= 3 ? (1.0, 1.0, 0.5) : parse.(Float64, args[4:end])
solution = oscillating_threebands(n, epsilon; weights, options...)
periods = if length(args) < 3
    solution.target.q isa BigFloat ? 6 : nothing
elseif args[3] == "all"
    nothing
else
    parse(Int, args[3])
end
isnothing(periods) || periods > 0 || error("Число периодов должно быть положительным")
include("three_bands/samples.jl")
number(x) = @sprintf("%.12g", x)
paper = solution.normalization == :paper
ends_label = paper ? "[B, −B, −1, α, β, 1]" : "[−1, −q, q, L, R, 1]"
println("Концы полос ", ends_label, " = [", join((band_edge_label(x, number) for x in solution.ends), ", "), "]")
println("Плиток сверху = ", n-solution.filter.m, ", снизу = ", solution.filter.m)
println("Модули двух склеек = ", solution.moduli)

traces = []
values = []
errors = []
view = isnothing(periods) ? "полные полосы" : "до $periods периодов на полосу"
layout = Dict{String,Any}("height" => 750, "showlegend" => false,
    "title" => "n = $n · ε = $epsilon · сверху $(n-solution.filter.m), снизу $(solution.filter.m) · $(solution.normalization) · $view",
    "grid" => Dict("rows" => 3, "columns" => 1, "pattern" => "independent"))
for band in 1:3
    samples = sample_threeband(solution, band, periods)
    axis_x, xlabel = detail_axis(solution, band, samples.z)
    push!(values, samples.value)
    push!(errors, samples.error)
    suffix = band == 1 ? "" : string(band)
    push!(traces, Dict("type" => "scatter", "mode" => "lines", "name" => "E$band",
        "xaxis" => "x$suffix", "yaxis" => "y$suffix", "x" => axis_x, "y" => errors[end]))
    layout["xaxis$suffix"] = Dict("title" => xlabel, "range" => collect(extrema(axis_x)))
    layout["yaxis$suffix"] = Dict("title" => "E$band", "range" => [-1.1, 1.1],
                                  "tickvals" => [-1, 0, 1])
end

buttons = []
for (label, data, normalized) in (("Взвешенная ошибка / ε", errors, true), (paper ? "Дробь f(x)" : "Дробь f(z)", values, false))
    axes = Dict{String,Any}()
    for band in 1:3
        axis = band == 1 ? "yaxis" : "yaxis$band"
        center = band == 1 ? -1 : 1
        width = epsilon / solution.weights[band]
        axes["$axis.range"] = normalized ? [-1.1, 1.1] : center .+ [-1.1width, 1.1width]
        axes["$axis.tickvals"] = normalized ? [-1, 0, 1] : [center-width, center, center+width]
    end
    push!(buttons, Dict("label" => label, "method" => "update", "args" => (Dict("y" => data), axes)))
end
layout["updatemenus"] = [Dict("type" => "buttons", "direction" => "right",
    "x" => 1, "xanchor" => "right", "y" => 1.12, "buttons" => buttons)]

suffix = haskey(options, :upper_tiles) ? "-n$n-upper$(options.upper_tiles)" : ""
paper || (suffix *= "-welding")
output = joinpath(mkpath(joinpath(@__DIR__, "../output")), "oscillating_threebands$suffix.html")
renderer = read(joinpath(@__DIR__, "../vendor/plotly/plotly-basic.min.js"), String)
figure = StiefelFourBands._plot_json(Dict("data" => traces, "layout" => layout))
open(output, "w") do io
    print(io, """<!doctype html><html lang="ru"><meta charset="utf-8">
        <title>Колебания на трёх полосах</title><div id="plot"></div><script>""",
        renderer, "</script><script>const fig=", figure,
        ";Plotly.newPlot('plot',fig.data,fig.layout,{responsive:true});</script></html>")
end
println("График сохранён в ", abspath(output))
