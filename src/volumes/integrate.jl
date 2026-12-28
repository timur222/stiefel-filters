include("wp.jl")
include("charts.jl")
include("entropy.jl")
include("genus.jl")

function radical_inverse(n,base)
    s,f = 0.,1.0/base
    while n>0
        n,r = divrem(n,base)
        s += r*f
        f /= base
    end
    s
end

# One random translation of a Halton point set in each of 14 sectors.
# Repetitions use independent translations; accumulate whole repetitions
# before computing uncertainties. Order of addition does not depend on -t.
function sector_integral(tree,t,pts,shift,grid,scale,degrees)
    weight = ntuple(_->similar(grid.nodes),3)
    v = zeros(2,3,length(degrees))
    for p in pts
        s = ntuple(i->max(mod(p[i]+shift[i],1.),1e-6),3)
        logs = gap_logs(tree,s,scale)
        wp = interpolate_wp(grid.table[t],grid.nodes,s,weight)
        ev = entropy_density(logs) * (2scale/prod(s))^3
        (isfinite(ev) && ev>=0) || error("non-finite entropy weight at $logs")
        for (j,n) in enumerate(degrees)
            g = bandgenus(logs,n)
            v[1,g,j] += wp
            v[2,g,j] += ev
        end
    end
    v ./ length(pts)
end

function band_volumes(degrees; grid_order=8, step=.16, samples=512,
                      repeats=6, seed=2026, scale=4.,verbose=false)
    (!isempty(degrees) && all(n->n>=1,degrees)) || error("use degree ≥ 1")
    3<=grid_order<=14 || error("grid order must lie between 3 and 14")
    0.02<=step<=0.3 || error("ODE step must lie between 0.02 and 0.3")
    1<=scale<=6 || error("invalid grid scale")
    samples>0 && repeats>=2 || error("choose samples > 0 and repeats ≥ 2")
    trees = gap_trees()
    grid = wp_grid(trees,grid_order,scale,step)
    if verbose
        println(stderr,"WP grid integral = ",grid.volume)
        w5 = grid.faces[(3,4)]
        w44 = grid.faces[(2,4)]
        println(stderr,"W5 = ",w5,", W4^2 = ",w44,", WP genus-1 coefficient = ",2pi^1.5*(w5+sqrt(2)*w44))
        flush(stderr)
    end
    rng = MersenneTwister(seed)
    shifts = [Tuple(rand(rng,3)) for t in trees, r in 1:repeats]
    pts = [(radical_inverse(i,2),radical_inverse(i,3),radical_inverse(i,5)) for i=1:samples]
    chunks = [zeros(2,3,length(degrees)) for t in trees, r in 1:repeats]
    Threads.@threads for k in eachindex(chunks)
        t = mod1(k,length(trees))
        chunks[k] = sector_integral(trees[t],t,pts,shifts[k],grid,scale,degrees)
    end
    raw = cat((sum(chunks[:,r]) for r in 1:repeats)...;dims=4)
    totals = sum(raw;dims=2)
    normalized = (raw ./ totals) .* [grid.volume,ENTROPY_VOLUME]
    (;wp_volume=grid.volume,entropy_volume=ENTROPY_VOLUME,
        volumes=dropdims(mean(normalized;dims=4);dims=4),
        errors=dropdims(std(normalized;dims=4);dims=4)/sqrt(repeats),
        check=vec(mean(totals[:,:,1,:];dims=3)),
        check_errors=vec(std(totals[:,:,1,:];dims=3))/sqrt(repeats))
end
