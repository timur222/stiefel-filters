@testset "Crossed left slits, alternating signs and genus-three periods" begin
    f = crossed_fourbands(3,2,0.6,0.15; levels=(2,1))
    @test f isa CrossedFourBands
    @test source_genus(f) == 3
    @test f.n == 5
    @test all(diff(f.endpoints) .> 0)
    μ = elliptic_constants(f.T).mu
    # After gluing, the second rectangle starts one tile later. Each
    # descending left edge contains part of each original rectangle.
    for (j,(lo,hi)) in enumerate(((0,3),(3,1),(1,3),(3,0)))
        a,b = f.endpoints[2j-1:2j]
        target = isodd(j) ? 1 : -1
        for (x,height) in ((a,lo),(b,hi))
            @test StiefelFourBands.height_tiles(f,x,j) ≈ height atol=1e-7
            @test evaluate(f,x).direct ≈ target*(1-(-1)^height*μ) atol=1e-8
        end
        for x in range(a,b; length=13)
            row = wall_values(f,x,j)
            @test row.target == target
            @test abs(row.direct-target) <= μ + 1e-11
        end
    end
    Ω = period_parameters(f).omega
    @test Ω * [1,-1,1] ≈ (f.T/2) .* [3,1,3] atol=1e-8
    z = 0.3 + 0.2im
    sc = evaluate(f,z; method=:sc).direct
    @test evaluate(f,z; method=:theta).direct ≈ sc atol=1e-8
    @test evaluate(f,conj(z)).direct ≈ conj(sc)
    mktempdir() do dir
        loaded = load_filter(save_filter(joinpath(dir,"crossed.toml"),f))
        @test loaded isa CrossedFourBands
        @test loaded.levels == f.levels
        @test loaded.endpoints == f.endpoints
        @test evaluate(loaded,z).direct ≈ sc atol=1e-9
        fig = StiefelFourBands._figure(loaded; bands=[2,4],samples=17)
        @test length(fig["data"]) == 2
        ymin,ymax = fig["layout"]["yaxis"]["range"]
        @test ymin < -1 < ymax < 0
    end
    for levels in ((0,1),(2,2),(1.5,1))
        @test_throws ArgumentError crossed_fourbands(3,2,0.6,0.15; levels)
    end
    @test_throws ArgumentError crossed_fourbands(3,2,0.6,-1.)
    @test_throws ArgumentError crossed_fourbands(3,2,0.6,1.)
end

@testset "Two one-tile sheets give a rational double cover" begin
    f = crossed_fourbands(1,1,0.85,0.12)
    @test f.levels == (0.5,0.5)
    λ = f.geom.critical
    @test imag(λ) > 0
    tip = f.h + im*f.T/2
    w = elliptic_constants(f.T).scale * StiefelFourBands.elliptic_value(tip,f.T)
    @test evaluate(f,λ).direct ≈ w atol=1e-8
    # The critical points λ and conj(λ) map to w and conj(w). Sending
    # each pair to 0 and ∞ must give a constant times the squaring map.
    ratio(z,p) = (z-p)/(z-conj(p))
    e = f.endpoints
    factor = ratio(evaluate(f,e[1]).direct,w) / ratio(e[1],λ)^2
    for z in (e[4],e[7],(e[2]+2e[3])/3,e[1]-1,e[8]+1,0.3+0.2im)
        @test ratio(evaluate(f,z).direct,w) ≈ factor*ratio(z,λ)^2 atol=1e-8
    end
end

@testset "Crossed filters on prescribed intervals" begin
    S = StiefelFourBands
    f = crossed_fourbands(5,4,.62,.15; levels=(2,2))
    @test f.diagnostics.counts == (5,5,4,4)
    @test S.sc_coordinate(f,f.geom.critical) ≈ .15+1.24im atol=2e-9
    z = 0.3+0.2im
    @test theta_coordinate(ThetaCurve(f.geom),z) ≈ S.sc_coordinate(f,z) atol=1e-8
    @test evaluate(f,z).direct ≈ evaluate(f,z;method=:theta).direct atol=1e-8
    same = synthesize_crossed(f.endpoints,9)
    @test same.T ≈ f.T
    @test same.h ≈ f.h
    @test same.geom.e == f.geom.e
    E = copy(f.endpoints)
    E[4] -= .02*(E[4]-E[3])
    E[5] += .02*(E[6]-E[5])
    trimmed = synthesize_crossed(E,9;counts=(5,5,4,4))
    @test trimmed.endpoints == E
    @test trimmed.geom.e ≈ f.geom.e atol=1e-8
    @test trimmed.T ≈ f.T
    @test_throws ArgumentError synthesize_crossed(E,9;counts=(5,5,4,3))
    @test_throws ArgumentError synthesize_crossed(reverse(E),9)
    @test_throws ArgumentError crossed_fourbands(0,4,.5,.1)
    @test_throws ArgumentError crossed_fourbands(2,3,.5,.1;levels=(1,1.1))

    # The outermost working ends are strictly inside the maximal walls.
    bands = [-4,-3,-2,-1,1,2,3,4]
    g = synthesize_crossed(bands,8;counts=(4,4,4,4))
    @test g.geom.e ≈ [-6,-3,-2,-1,1,2,3,6] atol=1e-7
    @test g.endpoints == bands
    @test abs(evaluate(g,0.).direct) < 1e-9
    for j in 1:4
        x,y = bands[2j-1:2j]
        μ = elliptic_constants(g.T).mu
        @test all(t->abs(evaluate(g,t).direct-(-1)^(j-1)) <= μ+1e-10, range(x,y;length=41))
    end
    mktempdir() do dir
        saved = save_filter(joinpath(dir,"crossed.toml"),g)
        @test load_filter(saved).endpoints == g.endpoints
        d = TOML.parsefile(saved)
        d["h"] += .1
        open(io->TOML.print(io,d),saved,"w")
        @test_throws S.GeometryError load_filter(saved)
    end
end
