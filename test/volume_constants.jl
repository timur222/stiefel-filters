module TestVolumeConstants
using Test
include(joinpath(@__DIR__, "..", "bin", "volume_constants.jl"))
const VC = VolumeConstants
const HT = VC.HyperbolicTwo

@testset "Degree two, full chamber" begin
    v = HT.hyperbolic_two(32;X=96.)
    @test v ≈ 0.263957298456 atol=2e-10
    @test HT.CATALAN == VC.ENTROPY_VOLUME
    @test VC.clausen(pi/2) ≈ HT.CATALAN atol=1e-14
    @test VC.direct_volume(16) ≈ v atol=.0001
    @test VC.search(v).err > 1e-9
    # Compare both analytic partial derivatives with a centered difference.
    y,z,h = 1.1,2.4,1e-5
    p,du,dv,dw = HT.klein(y,z)
    @test all(>(0),p) && sum(abs2,p)<1
    for (i,(a,b)) in enumerate(((h,0.),(0.,h)))
        q = first(HT.klein(y+a,z+b))
        r = first(HT.klein(y-a,z-b))
        @test collect((q.-r)./(2h)) ≈ [du[i],dv[i],dw[i]] atol=1e-8
    end
end

@testset "Degree two, triple collisions" begin
    c = VC.elliptic_constant()
    @test c ≈ 24VC._ENTROPY_COEFFICIENT/pi^2 atol=5e-15
    s = VC.section(2000.,24)
    @test s.ratio ≈ c atol=6e-5
    @test s.full ≈ pi/(2sqrt(3)) atol=.003
    @test s.second ≈ 5pi/(6sqrt(3))+1.5log(3) atol=5e-6
end
end
