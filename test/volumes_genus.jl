module TestVolumeGenus

using Random, Test
include(joinpath(@__DIR__, "..", "src", "volumes", "genus.jl"))

# Integrate the original algebraic differential after x=L+(R-L)sin²(t).
# Composite Simpson quadrature, independent of the logistic Gauss rule.
function reference_flux(A,B,C,D,X)
    function integral(f,L,R,stop=R)
        n = 768
        h = asin(sqrt((stop-L)/(R-L)))/n
        t(i) = f(L+(R-L)*sin(i*h)^2)
        (2h/3)*(t(0)+t(n)+4sum(t,1:2:n-1)+2sum(t,2:2:n-2))
    end
    w(x) = inv(sqrt(x*(x-A)*(D-x)))
    ξ = integral(x->x*w(x),B,C)/integral(w,B,C)
    p(x) = (ξ-x)/sqrt(x*(C-x)*(D-x))
    q(x) = (x-ξ)/sqrt(x*(x-A)*(x-B))
    left = integral(p,A,B)
    right = integral(q,C,D)
    total = left+right
    full = integral(x->1/sqrt(x),A,D)
    left/total,integral(q,C,D,X)/total,integral(x->1/sqrt(x),A,D,B)/full,
        1-integral(x->1/sqrt(x),A,D,C)/full
end

function reflected(a,l,g,r)
    b = _bgplus(a,l)
    c = _bgplus(b,g)
    d = _bgplus(c,r)
    (0.,r-c,g-b+(d-c),l-a+(d-b))
end

@testset "Three-band genus and harmonic flux" begin
    @test_throws ArgumentError bandgenus(zeros(4),0)
    @test bandgenus(zeros(4),1) == 1
    @test_throws ArgumentError bandgenus(zeros(5),3)
    @test_throws ArgumentError bandgenus((NaN,0.,0.,0.),2)
    @test bandgenus(zeros(4),2) == 1 # B lies at sqrt(A D)
    @test bandgenus(log.((1.,.5,.5,2.)),2) == 1 # C lies at sqrt(A D)
    @test bandgenus(log.((1.,.5,1.,1.5)),2) == 2
    @test bandgenus(zeros(4),3) == 2
    @test bandgenus(zeros(4),11) == 3
    # Inversion-invariant configurations, A=1 and D=9.
    for n in 2:11
        @test bandgenus(log.((1.,.5,4.5,3.)),n) == (iseven(n) ? 2 : 3)
        B = 2.95
        @test bandgenus(log.((1.,B-1,9/B-B,9-9/B)),n) == (iseven(n) ? 2 : 1)
    end
    @test last(_bgflux(0.,0.,0.,0.,-1000.)) == 0.
    rng = MersenneTwister(9891)
    for _ in 1:80
        x = Tuple(-4 .*rand(rng,4))
        A,B,C,D = cumsum(exp.(collect(x)))
        X = C+(D-C)*rand(rng)
        f,j,l,r = reference_flux(A,B,C,D,X)
        lt,rt = _bgphase(x...,1)
        @test isapprox(l,lt; atol=1e-9)
        @test isapprox(r,rt; atol=1e-9)
        ft,jt = _bgflux(x...,log((X-C)/(D-X)))
        @test isapprox(f,ft; atol=1e-9)
        @test isapprox(j,jt; atol=1e-9)
        @test bandgenus(x,2) == (B<sqrt(A*D)<C ? 2 : 1)
    end
    for n in (2,3,4,11), scale in (5.,100.,1.e6), _ in 1:40
        x = Tuple(-scale .*rand(rng,4))
        @test bandgenus(x,n) == bandgenus(reflected(x...),n)
        @test bandgenus(x,n) == bandgenus(x .+ 7.5,n)
    end
end
end
