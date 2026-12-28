# A direct quadrature of the real WP chamber. See docs/volume-constants.md.
include(joinpath(@__DIR__, "..", "src", "volumes", "wp.jl"))
include(joinpath(@__DIR__, "..", "src", "volumes", "charts.jl"))

# All cyclic markings give the same log-gap density. Prefer smaller
# differences between consecutive logarithms in the shooting problem.
function compact_density(l; h)
    logs = l
    best = Inf
    for _ in 1:length(l)+2
        jumps = diff(l)
        cost = sum(abs,jumps) + 2maximum(jumps;init=0.) - .1*(l[1]-l[end])
        if cost < best
            best,logs = cost,l
        end
        l = rotate_gaps(l)
    end
    wp_density(logs;h)
end

function gauss_rule(n)
    a = eigen(SymTridiagonal(zeros(n),[k/sqrt(4k^2-1) for k=1:n-1]))
    a.values, 2 .* a.vectors[1,:].^2
end

function wp_constant(m,cut,scale,h)
    # First panel [0,cut] by even extension, including the value at zero.
    # Second panel [cut,1] by ordinary Gaussian quadrature.
    u,a = gauss_rule(7)
    v,b = gauss_rule(m)
    nodes = [0.; u[5:end].*cut; (v .+ 1)*((1-cut)/2) .+ cut]
    weights = [a[4]*cut/2; a[5:end]*cut; b*((1-cut)/2)]
    g = wp_quadrature(gap_trees(),nodes.^2,weights,scale,h,compact_density)
    W4 = sqrt(g.faces[(2,4)])
    W5 = g.faces[(3,4)]
    W6 = g.volume
    (;m,cut,scale,h,W4,W5,W6,ratio=W6/pi^3,difference=W6-50pi^3,
        cusp_coefficient=2pi^1.5/(3W4))
end

if abspath(PROGRAM_FILE) == @__FILE__
    isempty(ARGS) || ARGS == ["--full"] || error("usage: bin/wp_constant.jl [--full]")
    for params in ((9,.48,4.,.14),(10,.43,3.8,.115),(11,.46,4.2,.09))
        println(wp_constant(params...))
        flush(stdout)
        isempty(ARGS) && break
    end
end
