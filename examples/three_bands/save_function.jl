using CairoMakie
using Printf
include("../../src/four_bands/StiefelFourBands.jl")
using .StiefelFourBands
include("samples.jl")

# julia --project=. examples/three_bands/save_function.jl 16 0.1 1 1 0.5
include("arguments.jl")
args, options = threeband_arguments(ARGS)
n = isempty(args) ? 16 : parse(Int, args[1])
epsilon = length(args) < 2 ? 0.1 : parse(Float64, args[2])
weights = length(args) <= 2 ? (1.0, 1.0, 0.5) : parse.(Float64, args[3:end])
sol = oscillating_threebands(n, epsilon; weights, options...)
paper = sol.normalization == :paper
rows = [sample_threeband(sol, band) for band in 1:3]
colors = ("#254d76", "#167459", "#a34526")
labels = ("E₁", "E₂", "E₃")
number(x) = @sprintf("%.4g", x)

fig = Figure(size=(1160, 640), fontsize=16, figure_padding=22)
Label(fig[0, 1:3], "Рациональная функция степени $n", fontsize=25, halign=:left)
Label(fig[1, 1:3], "Веса  ($(join(number.(weights), ", ")))     ·     ε = $(number(epsilon))     ·     Плиток сверху: $(n-sol.filter.m), снизу: $(sol.filter.m)     ·     Нормировка: $(sol.normalization)",
      color=:gray35, halign=:left)
overview = Axis(fig[2, 1:3], xlabel=paper ? "x" : "z", ylabel=paper ? "f(x)" : "f(z)")
B = Float64(sol.ends[1])
limit = paper ? max(2.0, 1.5B) : 1.0
for band in 1:3
    data = rows[band]
    xs = paper ? paper_plot_x(sol, data.z) : Float64.(data.z)
    if paper && band == 1
        # Draw both rays separately; the pole is a single projective point.
        for (lo, hi, edge) in ((-limit, -B, -limit), (B, limit, limit))
            keep = findall(x -> lo <= x <= hi, xs)
            xx = [xs[keep]; edge]
            yy = [data.value[keep]; welded_value(sol, edge).value]
            perm = sortperm(xx)
            lines!(overview, xx[perm], yy[perm]; color=colors[band], linewidth=2)
        end
    else
        lines!(overview, xs, data.value; color=colors[band], linewidth=2)
    end
    center = band == 1 ? -1 : 1
    width = epsilon / weights[band]
    levels = [center-width, center, center+width]
    a, b = sol.ends[2band-1:2band]
    axis_x, xlabel = detail_axis(sol, band, data.z)
    title = paper && band == 1 ? "$(labels[band])   |x| ≥ $(band_edge_label(a,number))" :
                        "$(labels[band])   [$(band_edge_label(a,number)), $(band_edge_label(b,number))]"
    ax = Axis(fig[3, band], title=title,
              titlesize=15, xlabel=xlabel, ylabel=band==1 ? (paper ? "f(x)" : "f(z)") : "",
              yticks=(levels, number.(levels)))
    hlines!(ax, levels[[1,3]]; color=:gray65, linestyle=:dash, linewidth=1)
    lines!(ax, axis_x, data.value; color=colors[band], linewidth=2)
    xlims!(ax, extrema(axis_x)...)
    ylims!(ax, center-1.18width, center+1.18width)
end
xlims!(overview, -limit, limit)
rowgap!(fig.layout, 8)
out = mkpath(joinpath(@__DIR__, "../../output"))
suffix = haskey(options, :upper_tiles) ? "-upper$(options.upper_tiles)" : ""
paper || (suffix *= "-welding")
for extension in ("svg", "png")
    path = joinpath(out, "rational-function-n$n$suffix.$extension")
    save(path, fig)
    println(abspath(path))
end
