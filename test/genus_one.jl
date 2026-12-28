module TestGenusOne
using Test
include(joinpath(@__DIR__, "..", "src", "volumes", "genus_one.jl"))
include(joinpath(@__DIR__, "..", "src", "volumes", "genus.jl"))
include(joinpath(@__DIR__, "..", "bin", "genus_one_coefficient.jl"))
const G = GenusOne
const C = GenusOneCoefficient

@testset "Theta constants and the rectangle" begin
    @test G.aspect(log(2.)) ≈ 1 atol=2e-15
    @test G.logspan(1.) ≈ log(2.) atol=2e-15
    for t in (1e-13,1e-5,.3,.7,1.,2.,15.,150.,2000.)
        @test G.logspan(G.aspect(t)) ≈ t rtol=2e-13
        for n in (1,2,3,7,21)
            xs = G.lognodes(n,t)
            @test all(diff(xs).>0.)
            @test xs+reverse(xs) ≈ fill(-t,n+1) rtol=1e-13
            for j in 1:n-1
                x,d = G.contact(n,j,t)
                dt = 1e-5t
                fd = (first(G.contact(n,j,t+dt))-first(G.contact(n,j,t-dt)))/(2dt)
                @test d ≈ fd atol=1e-8
                # Independent phase via integration on the positive band.
                q = log(expm1(min(x,500.)))+max(0.,x-500.) - t - log(-expm1(x-t))
                phase = first(_bgmoments((-t,0.),q))/first(_bgmoments((-t,0.)))
                @test phase ≈ j/n atol=1e-10
            end
        end
    end
    for r in (.005,.2,.4,.5,.75,.98)
        a = r^3*(2+r)/(1+2r)
        @test exp.(G.lognodes(3,-log(a))) ≈ [a,r^2,a/r^2,1.] rtol=1e-13
    end
    @test_throws ArgumentError G.lognodes(0,1.)
    @test_throws ArgumentError G.logspan(0.)
end

@testset "Open hole, including the edge cells" begin
    for n in (1,2,3,6,9), t in (.15,1.,10.)
        x = exp.(G.lognodes(n,t))
        A,D = first(x),last(x)
        genus(b,c) = bandgenus(log.((A,b-A,c-b,D-c)),n)
        for j in 1:n
            l,r = x[j],x[j+1]
            @test genus(l+(r-l)/4,l+3(r-l)/4)==1
            if j>1 && j<n
                @test genus(l,r)==1
            end
            if j<n
                @test genus((l+r)/2,(r+x[j+2])/2)>1
            end
        end
    end
end

@testset "Genus-one volumes" begin
    @test G.hyperbolic(1)==G.CATALAN
    @test G.hyperbolic(2;order=24) ≈ .652008295721 atol=2e-8
    @test G.hyperbolic(3;order=28) ≈ .579638615186 atol=2e-7
    @test G.hyperbolic(4;order=28) ≈ .537839803528 atol=2e-7
    a = C.coefficient()
    @test a.c ≈ .80283949814976 atol=1e-12
    @test a.avg_S ≈ C.direct_S(first(C.beta_logK(10)),8192) atol=2e-11
    if "--wp" in ARGS
        grid = G.wp_grid(G.gap_trees(),7,4.,.16)
        @test G.wp_volume(1,grid;order=16) ≈ grid.volume atol=.2
        @test G.wp_volume(2,grid;order=16) ≈ 1174.08 atol=.6
    end
end
end
