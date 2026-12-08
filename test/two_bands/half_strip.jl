module TwoBandHalfStripTests
using Test
include("../../src/two_bands/half_strip.jl")
using .TwoBandHalfStrip

@testset "Two bands: degree-four partial seam" begin
    stop = (-2+sqrt(3), 6-sqrt(35))
    pass = (3-2sqrt(2), 3+2sqrt(2))
    f = two_band_filter(4, stop, pass; weights=(3,1))
    exact(x) = 8x^2/(8x^2+(x^2-4x+1)^2)
    @test maximum(abs(response(f,x)-exact(x)) for x in range(-10,10; length=2001)) < 3e-13
    @test f.error_lower ≈ 1/3 rtol=2e-12
    @test f.error_upper ≈ 1/3 rtol=2e-12
    @test response(f,Inf) == response(f,-Inf) == 0
    knots = turning_points(f)
    expected = sort([stop..., pass..., -1, 0, 1, 2-sqrt(3), 2+sqrt(3)])
    @test first.(knots) ≈ expected atol=1e-12
    @test last.(knots) ≈ exact.(expected) atol=1e-12
end

@testset "Two bands: orders, scales and orientation" begin
    @test response(two_band_filter(0,(-2,-1),(1,3); weights=(3,1)),Inf) == 0.25
    f = two_band_filter(2,(-2,-1),(1,3))
    @test all(x -> response(f,x) ≈ 3/(3+(x-2)^2), -8:8)
    sharp = two_band_filter(2,(-2,-1),(1,3); weights=(1e100,1e-100))
    @test response(sharp,2) ≈ 1
    @test response(sharp,nextfloat(2.0)) < 1e-100
    f = two_band_filter(12,(-1000,-0.01),(1,3); weights=(2,5))
    g = two_band_filter(12,(0.01,1000),(-3,-1); weights=(6,15))
    @test f.error_upper/f.error_lower ≈ 1 rtol=2e-11
    @test g.error_upper ≈ 3f.error_upper rtol=2e-11
    @test all(x -> response(f,x) ≈ response(g,-x), -1100:0.5:10)
    @test response(f,-1000) < f.error_upper/2   # Inactive endpoint for this full seam
    # The stop coordinate differences need more precision than their common offset.
    narrow = two_band_filter(8,(-1e-10,-1e-12),(1,2))
    @test narrow.error_upper/narrow.error_lower ≈ 1 rtol=2e-11
    @test all(x -> 0 <= response(narrow,x) <= 1, (-1e-10,-3e-11,-1e-12,0,1.5,2))
    @test_throws ArgumentError two_band_filter(3,(-2,-1),(1,3))
    @test_throws ArgumentError two_band_filter(4,(-2,1),(1,3))
    @test_throws ArgumentError two_band_filter(4,(-2,-1),(1,3); weights=(0,1))
end
end
