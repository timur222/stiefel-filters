# A full period spans two successive tiles. Select welding-chart endpoints of
# the window using tile numbers, without visiting the preceding extrema.
function plot_nodes(solution, band, periods)
    f = solution.filter
    chart_band = solution.reflected && band != 1 ? 5-band : band
    lo, hi = ((0, f.n), (0, f.m), (f.m, f.n))[chart_band]
    function abscissa(j)
        block = chart_band == 3 || j > f.m ? 2 : 1
        wall = band == 1 ? -1 : 1
        x = StiefelFourBands.welded_wall(f, block, wall, j, solution.target).x
        solution.reflected ? solution.target.q / x : x
    end
    if !isnothing(periods) && periods < cld(hi - lo, 2)
        lo += fld(hi - lo - 2periods, 2)
        return sort!(abscissa.(lo:lo+2periods))
    end
    a, b = solution.welding_ends[2band-1:2band]
    contacts = filter(x -> a < x < b, abscissa.(lo:hi))
    sort!([a; contacts; b])
end

function sample_threeband(solution, band, periods=nothing)
    nodes = plot_nodes(solution, band, periods)
    pole = -sqrt(solution.target.q)
    if band == 1 && first(nodes) < pole < last(nodes) && pole ∉ nodes
        insert!(nodes, searchsortedfirst(nodes, pole), pole)
    end
    steps = max(20, cld(300, length(nodes)-1))
    xs = [first(nodes)]
    for (a,b) in zip(nodes, Iterators.drop(nodes, 1))
        # Interpolate in the original chart, retaining every contact and crossing infinity smoothly.
        u, v = log(abs(a)), log(abs(b))
        for k in 1:steps-1
            push!(xs, clamp(sign(a)*exp(u+(v-u)*(k/steps)), a, b))
        end
        push!(xs, b)
    end
    rows = [StiefelFourBands._welded_chart_value(solution, z, band) for z in xs]
    (; z=xs, value=[r.value for r in rows], error=[r.normalized for r in rows])
end

# Screen coordinates can round to Float64 after the projective map, even
# when resolving the small gap from ±1 in the public API needs extra bits.
paper_plot_x(solution, zs) = [Float64(StiefelFourBands._paper_x(solution.target.q, z, +)) for z in zs]

function detail_axis(solution, band, zs)
    if solution.normalization == :paper && !(solution.target.q isa BigFloat)
        xs = paper_plot_x(solution, zs)
        if band == 1
            xs = inv.(xs) # continuous through the stopband point at infinity
        end
        allunique(xs) && return (xs, band == 1 ? "1/x   (∞ ↦ 0)" : "x")
    end
    Float64.(log10.(abs.(zs))), "log₁₀|z|  (координата склейки)"
end

# Preserve visible distinctions when a rounded paper endpoint looks like ±1.
function band_edge_label(x, format)
    base = x < 0 ? -1 : 1
    label = format(x)
    if x != base && label == format(base)
        gap = x - base
        return "$base $(gap < 0 ? "−" : "+") $(format(abs(gap)))"
    end
    label
end
