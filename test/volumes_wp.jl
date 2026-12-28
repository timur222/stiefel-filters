module TestVolumeWP
using Test
include(joinpath(@__DIR__,"..","src","volumes","integrate.jl"))

@testset "WP metric from accessory parameters" begin
    # Four-punctured sphere, marks 0,1/2,1,∞. The map 4z(1-z)
    # covers the three-punctured sphere. Value of G in the log gap ratio,
    # also checked by an independent Runge-Kutta integration.
    a = wp_metric([0.,0.];h=.08)
    @test a.q[1] ≈ -.5 atol=1e-10
    @test exp.(a.W) ≈ fill(sqrt(2)/pi,2) atol=1e-7
    @test a.G[1]*16 ≈ 1.60536616 atol=2e-6
    @test 0.9 < wp_metric([-200.,0.]).G[1]*200^3/pi^3 < 1
    @test_throws ArgumentError wp_metric([-800.,0.])
    for logs in ([0.,-.4,-1.7,-.8],[-15.,0.,-30.,-10.])
        a = wp_metric(logs;h=.12)
        @test isposdef(Symmetric(a.G))
        @test a.skew < 1e-6 && a.residual < 1e-6
        @test wp_density(logs) ≈ wp_density(logs.+12) rtol=2e-7
        @test wp_density(logs) ≈ wp_density(reverse(logs)) rtol=2e-6
        cur = logs
        for _=1:6
            cur = rotate_gaps(cur)
            @test wp_density(logs;h=.09) ≈ wp_density(cur;h=.09) rtol=5e-6
        end
        @test cur ≈ logs atol=1e-10
    end
end

@testset "Chamber integration" begin
    trees = gap_trees()
    @test length(trees)==14
    @test wp_sample(trees[1],(0.,0.,0.),4.,.15) ≈ pi^4.5
    @test all(length(unique(first.(t)))==4 for t in trees)
    @test length(unique(gap_logs(t,(.4,.6,.8),4.) for t in trees))==14
    a = wp_grid(trees,7,4.,.16)
    @test 1540 < a.volume < 1560
    w = ntuple(_->similar(a.nodes),3)
    for k=1:14
        s = (.53,.82,.64)
        y = interpolate_wp(a.table[k],a.nodes,s,w)
        @test y ≈ wp_sample(trees[k],s.^2,4.,.16) rtol=.03
    end
    r = band_volumes([2,3]; grid_order=3,samples=8,repeats=3)
    @test r.volumes[1,3,1]==r.volumes[2,3,1]==0
    @test all(isfinite,r.errors)
    for j in 1:2
        @test vec(sum(r.volumes[:,:,j];dims=2)) ≈ [r.wp_volume,r.entropy_volume]
    end
end
end
