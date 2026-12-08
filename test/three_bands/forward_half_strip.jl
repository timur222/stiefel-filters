module ForwardWeldingTests
using Test
include("../../src/three_bands/forward_half_strip.jl")
using .ForwardHalfStrip

@testset "Two successive weldings against the explicit degree-eight fraction" begin
    f = forward_welding(1,2,1)
    bands = band_endpoints(f)
    normalize(z) = (2z-sum(bands[2]))/(bands[2][2]-bands[2][1])
    expected = ((-sqrt((13-sqrt(7))/8),-sqrt((3sqrt(15)-3)/8)),(-1.,1.),
                (sqrt((sqrt(187)-5)/8),sqrt((15-3sqrt(3))/8)))
    @test maximum(abs(normalize(bands[i][j])-expected[i][j]) for i in 1:3, j in 1:2) < 3e-13
    function exact(z)
        t = 2normalize(z)^2-1
        d = 2*(5-4t)^2
        d/(d+(8t^2-4t-3)^2)
    end
    for (side,rect) in ((:left,f.left),(:right,f.right))
        for x in (0.,0.17,0.42,0.88,1.), y in (0.17,0.55,0.91,1.)
            pt = rectangle_point(f,side,0,x,y)
            @test pt.value ≈ exact(pt.z) atol=5e-12 rtol=3e-12
        end
        for t in (1.1,2.,4.,6.9)
            x = ForwardHalfStrip.rectangle_edge(t-1,rect.level,rect.width)
            pt = rectangle_point(f,side,0,x,0.)
            central = side==:left ? central_point(f,acosh(t),1,1.) : central_point(f,acosh(t),0,0.)
            @test pt.z ≈ central.z atol=5e-13
            @test pt.value ≈ central.value atol=5e-13
        end
    end
    for x in (0.,0.4,1.3,4.), j in 0:1, phase in (0.,0.31,0.72,1.)
        pt = central_point(f,x,j,phase)
        @test pt.value ≈ exact(pt.z) rtol=1e-12 atol=9e-13
    end
    loggaps = band_log_gaps(f)
    @test exp(loggaps[1]) ≈ bands[2][1]-bands[1][2]
    @test exp(loggaps[2]) ≈ bands[3][1]-bands[2][2]
    @test maximum(seam_residuals(f)) < 3e-12
    for z in (-1.434+0.013im,1.42934+0.02537im,0.2+0.13im,-6+4im,-1.47,-1.465,0.,1.4,1.48,12.)
        @test physical_point(f,z).value ≈ exact(z) atol=5e-13
    end
    for side in (:left,:right), tile_y in (0.25,0.8)
        pt = rectangle_point(f,side,0,0.43,tile_y)
        addr = physical_point(f,pt.z)
        rect = side==:left ? f.left : f.right
        oriented_height = side==:left ? rect.tileheight : -rect.tileheight
        expected_d = 0.43+im*(tile_y-Int(addr.remote))*oriented_height
        @test addr.chart==side && abs(addr.coordinate-expected_d)<2e-13
    end
    @test physical_point(f,1e305).value==0.
end

@testset "Fixed Fourier order, distinct seams and long blocks" begin
    for (ml,k,mr) in ((3,5,2),(125,250,125),(125_000,250_000,125_000),(1,250_000,249_999))
        f = forward_welding(ml,k,mr; levels=(8.,10.),seams=(4.5,9.),order=24)
        @test maximum(seam_residuals(f)) < 3e-12
        @test all(isfinite,band_log_gaps(f))
        @test imag(central_point(f,1.3,k÷2,0.3).z)>0
        for side in (:left,:right)
            pt = rectangle_point(f,side,0,0.3,0.6)
            @test imag(pt.z)>0 && isfinite(pt.value)
        end
        central = central_point(f,.7,k÷2,.36)
        @test physical_point(f,central.z).value ≈ central.value atol=2e-9
    end
    f = forward_welding(1,2,1; seams=(8.,10.))
    @test maximum(seam_residuals(f)) < 3e-12
    @test_throws ArgumentError forward_welding(2,2,1)
end

include("../../src/three_bands/bounded_half_strip.jl")

@testset "Independent reconstruction from the output bands" begin
    levels,lambda = (6.,11.),0.4
    f = forward_welding(3,5,2; levels,seams=(4.5,8.),lambda)
    epsilon = lambda/(1+lambda)
    weights = (epsilon*(1+lambda*levels[1]^2),1.,epsilon*(1+lambda*levels[2]^2))
    ref = ThreeBandHalfStrip.three_band_filter(20,band_endpoints(f)...; weights)
    @test ref.error_upper ≈ epsilon rtol=2e-10
    for z in (-1.07+0.001im,0.3+0.05im,1.08+0.003im)
        w = ThreeBandHalfStrip.welding_coordinate(ref,z)
        y = inv(1+exp(ref.loglambda)*cosh(w)^2)
        @test physical_point(f,z).value ≈ y rtol=3e-10 atol=3e-11
    end
end
end
