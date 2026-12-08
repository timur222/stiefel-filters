module BoundedThreeBandTests
using Test
include("../../src/three_bands/bounded_half_strip.jl")
using .ThreeBandHalfStrip

@testset "Two partial seams of degree eight" begin
    pass = (-1,1)
    left = (-sqrt((13-sqrt(7))/8),-sqrt((3sqrt(15)-3)/8))
    right = (sqrt((sqrt(187)-5)/8),sqrt((15-3sqrt(3))/8))
    f = three_band_filter(8,left,pass,right; weights=(11,1,17))
    function exact(x)
        t = 2x^2-1
        d = 2*(5-4t)^2
        d/(d+(8t^2-4t-3)^2)
    end
    @test maximum(abs(response(f,x)-exact(x)) for x in range(-4,4,length=4001)) < 3e-13
    @test tanh.(f.nodes) ≈ [-1,1]/sqrt(2) atol=2e-13
    @test f.error_lower ≈ 1/3 rtol=2e-12
    @test f.error_upper ≈ 1/3 rtol=2e-12
    @test all(x -> 11response(f,x) ≈ 1/3, left)
    @test all(x -> 17response(f,x) ≈ 1/3, right)
    knots = turning_points(f)
    @test all(pt -> isapprox(last(pt),exact(first(pt)); atol=3e-13),knots)
    @test count(pt -> pt[2] == 1,knots) == 4
    # Both slits start where S=-7, at t=2 on opposite exterior rays.
    @test all(x -> any(pt -> abs(pt[1]-x)<1e-12,knots), (-sqrt(1.5),sqrt(1.5)))
    slits = welding_slits(f)
    @test [s.level for s in slits] == [1,3]
    @test all(s -> s.start ≈ acosh(7),slits)
    for z in (-3+2im, -0.5+0.1im, 1.07+0.02im, 2+3im, 1e5+im)
        w = welding_coordinate(f,z)
        @test real(w)>0 && 0<imag(w)<4pi
        @test inv(1+0.5cosh(w)^2) ≈ exact(z) rtol=2e-12
    end
end

@testset "Infinity, a free node in the gap, and an inactive stop band" begin
    bands = ((-2,-1.25),(-1,1),(1.25,2))
    f = three_band_filter(4,bands...)
    @test only(f.nodes) == 0
    exact(x) = 17/(17+8*(2x^2-1)^2)
    @test all(x -> response(f,x) ≈ exact(x), -3:0.01:3)
    @test f.error_upper ≈ 8/25
    @test all(pt -> isfinite(first(pt)), turning_points(f))
    @test response(f,Inf) == response(f,-Inf) == 0

    f = three_band_filter(4,bands...; weights=(1,1,1.3))
    zero_x = only([x for (x,y) in turning_points(f) if iszero(y)])
    @test zero_x > 2
    @test 1 <= f.error_upper/f.error_lower < 1+1e-10
    g = three_band_filter(4,bands...; weights=(2.6,2,2))
    @test maximum(abs(response(g,-x)-response(f,x)) for x in -8:0.01:8) < 1e-12
    @test g.error_upper ≈ 2f.error_upper rtol=1e-11

    single = TwoBandHalfStrip.two_band_filter(8,(1.25,2),(-1,1); weights=(3,1))
    f = three_band_filter(8,bands...; weights=(1e-8,1,3))
    @test all(>(0),f.nodes)
    @test maximum(abs(response(f,x)-response(single,x)) for x in -5:0.01:5) < 2e-12
    @test f.error_upper ≈ single.error_upper rtol=1e-10
    constant = three_band_filter(0,bands...; weights=(2,3,7))
    @test response(constant,Inf) ≈ 3/10
    @test_throws ArgumentError three_band_filter(5,bands...)
    @test_throws ArgumentError three_band_filter(4,(-2,-1),(-1,1),(2,3))
    @test_throws ArgumentError three_band_filter(4,bands...; weights=(1,0,1))
end
end
