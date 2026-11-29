"""
    oscillating_threebands(n, epsilon; upper_tiles=n-2*fld(n,4), weights=(1, 1, 0.5), order=28, normalization=:paper)

Construct three free real bands with targets (-1, 1, 1) and positive weights.
Place upper_tiles tiles in the upper rectangle (block 2) and n-upper_tiles
in the lower rectangle (block 1). Both rectangles need at least one tile.
The half-width on band j is epsilon/weights[j]. The two positive bands
must have different half-widths for this partial-welding construction.
Compare the two seam phases and place the two inner cuts using their common
contact window. The interface uses Float64. Long rectangles use BigFloat
for the physical endpoints so that distinct bands remain representable.
In :paper coordinates (Bogatyrev–Garaev, (24)), ends are listed in cyclic
order [B, -B, -1, α, β, 1]. The stopband runs through infinity. Use
normalization=:welding for the original coordinate on [-1,1].
Use `welded_value(solution, x)` on any of the three closed bands.
"""
function oscillating_threebands(n::Integer, epsilon::Real; upper_tiles::Integer=n-2*fld(n,4),
                                weights=(1,1,0.5), order::Int=28, normalization=:paper)
    normalization in (:paper, :welding) || throw(ArgumentError("normalization must be :paper or :welding"))
    n >= 4 || throw(ArgumentError("at least four tiles are needed for the two blocks"))
    1 <= upper_tiles < n || throw(ArgumentError("upper_tiles must be between 1 and n-1"))
    m = n - upper_tiles
    length(weights)==3 && all(w -> isfinite(w) && w>0,weights) ||
        throw(ArgumentError("three positive finite weights are required"))
    w1,w2,w3 = Float64.(weights)
    w2 != w3 || throw(ArgumentError("the partial seam requires distinct weights on E2 and E3"))
    # Build the narrower passband first. x ↦ q/x then exchanges the two
    # passbands and maps the stopband to itself if their order is reversed.
    reflected = w2 < w3
    broad_weight,narrow_weight = minmax(w2,w3)
    phases = map((0, 1)) do offset
        welded_threebands(n, m, epsilon/w1; second_weight=narrow_weight/w1,
                          third_weight=broad_weight/w1, offset, order)
    end
    # Both phases share the same two bulk heights, including for odd n.
    selected = phases[1].excess >= phases[2].excess ? 1 : 2
    chosen = phases[selected]
    targets = map(f -> _weld_outer(f.modulus), phases)
    target = targets[selected]
    marks = map(phases, targets) do f, outer
        previous = welded_wall(f, 1, 1, m - 1, outer).x
        narrow = welded_wall(f, 1, 1, m, outer).x
        broad = welded_wall(f, 2, 1, m, outer).x
        (; previous, narrow, broad)
    end
    L = minimum(mark.narrow for mark in marks)
    tip = minimum(mark.broad for mark in marks)
    R = L + (tip - L) / 2
    maximum(mark.previous for mark in marks) < L < R < tip ||
        throw(ArgumentError("the phases have no resolved common contact window"))

    grids = (left=_weld_grid(chosen, :left), right=_weld_grid(chosen, :right),
             tip=_weld_grid(chosen, :tip))
    filter = merge(chosen, (; grids))
    seam_heights(wall) = map(i -> welded_wall_height(filter, i, wall, m), (1, 2))
    seam = (left=seam_heights(-1), right=seam_heights(1))
    cuts = reflected ? (target.q/R, target.q/L) : (L, R)
    welding_ends = [-1.0, -target.q, target.q, cuts..., 1.0]
    ends = normalization == :paper ? [_paper_x(target.q, z) for z in welding_ends] : welding_ends
    s = sqrt(target.q)
    gamma = normalization == :paper ? _paper_offset(1, -4s/(1+s)^2) : nothing
    (; filter, target, ends, welding_ends, normalization, gamma, marks, seam, reflected, weights=(w1,w2,w3), epsilon,
       moduli=map(f -> f.modulus, phases))
end
