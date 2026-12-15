@testset "Slit rectangles and the classical two-slit construction" begin
    plain = slit_filter(1,0.7im)
    @test source_genus(plain) == 1
    @test plain.T == 0.7
    @test length(plain.endpoints) == 4
    # A one-tile map is Möbius, so it preserves cross ratios.
    cr(x,a,b,c) = ((x-a)/(x-c))*((b-c)/(b-a))
    μ = elliptic_constants(plain.T).mu
    z = 0.2+0.35im
    w = evaluate(plain,z; method=:theta).direct
    @test cr(z,plain.endpoints[1:3]...) ≈ cr(w,-1-μ,-1+μ,1-μ) atol=1e-8

    f = slit_filter(9,0.35; right=[(4,0.6),(2,0.8)])
    old = solve_polygon(9,2,4,0.35,0.2,0.4)
    @test f isa SlitFilter
    @test source_genus(f) == 3
    # The old coordinates fix the second endpoint at zero.
    b = f.endpoints[2]
    normalize(x) = (x-b)/(1-b*x)
    @test normalize.(f.endpoints) ≈ old.endpoints atol=1e-7
    for x in (z,-0.4+0.1im,(f.endpoints[5]+f.endpoints[6])/2)
        @test evaluate(f,x;method=:theta).direct ≈ evaluate(old,normalize(x)).direct atol=1e-7
    end
end

@testset "Opposing cuts, absolute tile heights and reflection" begin
    left = [(3,0.6),(1,0.4)]
    right = [(3,0.7)]
    f = slit_filter(5,0.5; left,right)
    e = f.endpoints
    @test source_genus(f) == 4
    @test length(e) == 10 && all(diff(e) .> 0)
    @test (first(e),last(e)) == (-1.,1.)
    μ = elliptic_constants(f.T).mu
    for (j,heights) in enumerate(((5,3),(3,1),(1,0),(0,3),(3,5)))
        target = j <= 3 ? -1 : 1
        a,b = e[2j-1:2j]
        for (x,m) in zip((a,b),heights)
            @test StiefelFourBands.height_tiles(f,x,j) ≈ m atol=1e-7
            @test evaluate(f,x).direct ≈ target*(1-(-1)^m*μ) atol=1e-8
        end
        @test abs(wall_values(f,(a+b)/2,j).direct-target) <= μ + 1e-9
    end
    # Reflect the rectangle about Re U = 0, allowing different projective gauges.
    reflected = slit_filter(5,0.5; left=right,right=left)
    g(x,t) = (x-t)/(1-t*x)
    mirror(x) = g(-conj(g(x,e[2])),-reflected.endpoints[end-1])
    @test mirror.(e) ≈ reverse(reflected.endpoints) atol=1e-7
    z = -0.3+0.2im
    @test evaluate(reflected,mirror(z)).direct ≈ -conj(evaluate(f,z).direct) atol=1e-7
    mktempdir() do dir
        loaded = load_filter(save_filter(joinpath(dir,"slits.toml"),f))
        @test loaded isa SlitFilter
        @test loaded.endpoints ≈ e
        @test evaluate(loaded,z).direct ≈ evaluate(f,z).direct
        fig = StiefelFourBands._figure(loaded; samples=17,bands=[3,5])
        @test length(fig["data"]) == 2
        @test all(<(0),fig["data"][1]["y"]) && all(>(0),fig["data"][2]["y"])
    end
end

@testset "Invalid slit data" begin
    @test_throws ArgumentError slit_filter(5,0.)
    @test_throws ArgumentError slit_filter(5,0.4+0.2im)
    for cut in ((0,0.5),(5,0.5),(2.5,0.5),(2,0.),(2,2.),(2,NaN))
        @test_throws ArgumentError slit_filter(5,0.5; left=[cut])
    end
    @test_throws ArgumentError slit_filter(5,0.5; right=[(2,0.4),(2,0.6)])
    for d in (1.,1.2)
        @test_throws ArgumentError slit_filter(5,0.5; left=[(3,1.)],right=[(3,d)])
    end
end

@testset "Slit kernel in both directions and distinct banks" begin
    # Five slits, seven bands, source curve of genus six.
    f = slit_filter(9,0.6;left=[(2,.55),(6,.60)],right=[(3,.40),(5,.45),(7,.5)])
    @test source_genus(f)==6
    @test length(f.endpoints)==14
    @test f.diagnostics.unknowns==5*f.order
    @test f.diagnostics.slit_residual<1e-10
    @test issorted(f.endpoints)
    for x in (-2+0.0001im,-.4+.2im,.25+.3im,.01+.03im)
        w = slit_coordinate(f,x)
        @test slit_projection(f,w) ≈ x atol=2e-9
        @test evaluate(f,x).direct ≈ conj(evaluate(f,conj(x)).direct) atol=1e-10
    end
    for (side,list) in ((-1,f.left),(1,f.right)), (m,d) in list
        z = complex(side*(1-d/2),m*f.T)
        xl,xr = (slit_projection(f,z;bank) for bank in (:above,:below))
        @test abs(xl-xr)>1e-8
        @test slit_coordinate(f,xl) ≈ z atol=1e-8
        @test slit_coordinate(f,xr) ≈ z atol=1e-8
        @test evaluate(f,xl).direct ≈ evaluate(f,xr).direct atol=2e-9
        tip = complex(side*(1-d),m*f.T)
        @test slit_projection(f,tip;bank=:above) ≈ slit_projection(f,tip;bank=:below) atol=1e-13
    end
    @test_throws ArgumentError evaluate(f,.4;method=:sc)
    @test_throws ArgumentError slit_projection(f,1.1+im)
end
