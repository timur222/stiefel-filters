module TestHaarVolumes

using Test, LinearAlgebra, Random
include(joinpath(@__DIR__,"..","bin","haar_volumes.jl"))
include(joinpath(@__DIR__,"..","bin","haar_exact.jl"))
include(joinpath(@__DIR__,"..","bin","haar_constants.jl"))
using .HaarVolumes: HaarOne, HaarTwo, HaarMC, probabilities

@testset "Haar measure on the three-band chamber" begin
    @testset "closed forms from the rational coefficient table" begin
        @test_throws ArgumentError HaarConstants.probability(5)
        @test_throws ArgumentError HaarConstants.probability(2;digits=0)
        refs = ("0.3947441599530435968703059428340964715922757312022248498743288457202806196112539769686424075572719812",
                "0.5618972904206845387093164541080192152349879391466629076779355318859913436217936092917094349498060010",
                "0.3210635178958614909629338496768220589988446452518323499834432702185248668952153772430533173974383415")
        for (i,s) in enumerate(refs)
            original=precision(BigFloat)
            y=HaarConstants.probability(i+1;digits=110)
            @test precision(BigFloat)==original
            setprecision(BigFloat,512) do
                @test abs(y-parse(BigFloat,s)) < big"1e-100"
                @test abs(y-HaarConstants.probability(i+1;digits=50)) < big"1e-55"
            end
            @test Float64(y) ≈ HaarOne.probability(i+1;order=24) atol=5e-12
        end
    end
    @testset "exact density and positive orbit integral" begin
        for (A,B,C,ref) in ((1//4,1//2,3//4,16.068279487668303),
                           (1//8,3//8,5//8,9.19310245700270),
                           (1//32,1//16,1//8,17.06229552026547))
            exact = HaarExact.expression(A,B,C)
            bounds = HaarExact.enclosure(exact)
            @test 0 < bounds.lower <= bounds.upper
            @test bounds.upper-bounds.lower < big"1e-44"
            @test Float64(bounds.lower) ≈ ref rtol=2e-15
            t,r,s = .-log.(Float64.((A,B,C)))
            o = HaarTwo.orbit(t,HaarTwo.rule(80))
            HaarTwo.fix_b!(o,r)
            @test HaarTwo.density(o,t,r,s)/Float64(A*B*C) ≈ ref rtol=5e-10
        end
        @test HaarExact.expression("0.25","5e-1","3/4")==HaarExact.expression(1//4,1//2,3//4)
        @test_throws ArgumentError HaarExact.expression(1//4,1//4,1//2)
    end
    @testset "conditional pair integral" begin
        # An independent, positive double integral, using half-angles.
        q = HaarOne.rule(18)
        for (a,l,r,d,e) in ((0.4,0.6,1.3,1.8,2.7),(0.02,0.02,0.025,0.05,0.07))
            W(x) = (16sin(x)*sin(x-a)*sin(d-x)*sin(e-x))^2
            val = HaarOne.triangle(l,r,HaarOne.weights(a,d,e),a,d,e)
            h = r-l
            ref = 2h^2*sum(w*v*sin(h*(x-y))^2*W(l+h*x)*W(l+h*y) for (x,w) in q, (y,v) in q)
            @test val ≈ ref rtol=5e-10
        end
        for (n,p) in ((1,1.),(2,.39474415995304),(3,.56189729042068),(11,.03929059042003))
            @test HaarOne.probability(n;order=20) ≈ p atol=2e-8
        end
        @test HaarOne.coefficient(order=20) ≈ 64.07815337 atol=3e-6
        @test HaarOne.coefficient2(order=20) ≈ 1714.090848 atol=3e-4
        @test_throws ArgumentError probabilities(0)
    end
    @testset "genus-two intervals" begin
        @test HaarTwo.coefficient(order=12,inner_order=16) ≈ 7.44533 atol=2e-4
        @test probabilities(1)==(1.,0.,0.)
        @test probabilities(2;first_order=20)[3]==0
        @test HaarTwo.probability(2;order=12,orbit_order=32) ≈ 1-.39474415995304 atol=2e-6
        p = probabilities(3;first_order=20,order=12,orbit_order=32)
        @test p[2] ≈ .4285003402 atol=2e-6
        @test p[3] ≈ .0096023694 atol=2e-6
        for t in (0.6,4.), n in (3,5,11), m in (1,n÷2,n-1)
            r = t-.7first(HaarTwo.GenusOne.contact(n,m,t))
            lo,hi = HaarTwo.interval(t,r,n,m)
            @test 0 <= lo < hi < r
            logs = log.(diff([0.,exp(-t),exp(-r),exp(-(lo+hi)/2),1.]))
            @test HaarMC.bandgenus(logs,n)==2
        end
    end
    @testset "matrix sample" begin
        U = HaarMC.special_unitary(Xoshiro(1))
        @test U'*U ≈ I
        @test det(U) ≈ 1
        mc = HaarMC.check([1,2,3];samples=256,seed=44)
        @test mc==HaarMC.check([1,2,3];samples=256,seed=44)
        @test all(sum(mc;dims=1).==1)
        @test mc[:,1]==[1,0,0] && mc[3,2]==0
        @test abs(mc[1,2]-.394744)<.15 && abs(mc[1,3]-.561897)<.15
    end
end
end
