module TestVolumeEntropy

using Test
using LinearAlgebra
include(joinpath(@__DIR__, "..", "src", "volumes", "entropy.jl"))

# Independent reference: differentiate the four finite Schwarz–Christoffel
# lengths directly by quadrature, without the discriminant or the gamma factor.
function volume_from_hexagon(logs)
    gaps = exp.(logs)
    x = cumsum(vcat(0.,gaps))
    dx = [k<j ? gaps[k] : 0. for j in 1:5,k in 1:3]
    # Gauss–Legendre after t = s³/(s³+(1-s)³).
    rule = eigen(SymTridiagonal(zeros(80), [k/sqrt(4k^2-1) for k in 1:79]))
    D = zeros(4,4)
    for i in 1:4, j in 1:80
        s = (1+rule.values[j])/2
        d = s^3+(1-s)^3
        t = s^3/d
        p = x[i]+t*gaps[i]
        value = rule.vectors[1,j]^2 * 3*cbrt(gaps[i])*s*(1-s)/d^(4/3)
        grad = [k==i ? 1/3 : 0. for k in 1:3]
        for r in 1:5
            r in (i,i+1) && continue
            value /= cbrt(abs(p-x[r]))
            for k in 1:3
                grad[k] -= ((1-t)*dx[i,k]+t*dx[i+1,k]-dx[r,k])/(3*(p-x[r]))
            end
        end
        D[i,1] += value
        D[i,2:4] .+= value .* grad
    end
    u,v,w,t = D[:,1]
    area = sqrt(3)/4*((v+w+t)^2 - v^2 - t^2 - (w+t-u)^2)
    3abs(det(D))/(16area^2)
end

@testset "Hyperbolic chamber density" begin
    for g in ([.2,.3,.25,.25], [.03,.19,.04,.74], [1.,1.,1.,1.])
        l = log.(g)
        rho = entropy_density(l)
        @test rho ≈ volume_from_hexagon(l) rtol=2e-9
        @test rho ≈ entropy_density(Tuple(reverse(l))) rtol=1e-10
        @test rho ≈ entropy_density(l .+ 200) rtol=1e-10
        # Apply x -> 1/x, exchanging the first and sixth markings.
        b = reverse(1 ./ cumsum(g))
        @test rho ≈ entropy_density(log.(diff(vcat(0.,b)))) rtol=1e-10
    end
    # A cluster of three consecutive points gives a polynomial tail.
    a = entropy_density((0.,-1e6,-1e6,-2.))
    b = entropy_density((0.,-5e5,-5e5,-2.))
    @test 0 < a < b
    @test b/a ≈ 4 rtol=1e-4
    @test_throws ArgumentError entropy_density([0.,-1.,-2.])
    @test_throws ArgumentError entropy_density([0.,-1.,-2.,Inf])
end

# Independent full-chamber quadrature. Within each of the 24 orders of
# the log gaps, the successive differences a,b,c range over (0,∞)^3.
function hexagon_volume(n)
    q = eigen(SymTridiagonal(zeros(n), [k/sqrt(4k^2-1) for k in 1:n-1]))
    p = [(4*(1+t)/(1-t),16*q.vectors[1,j]^2/(1-t)^2) for (j,t) in enumerate(q.values)]
    total = 0.
    for (a,wa) in p, (b,wb) in p, (c,wc) in p
        l = (0.,-a,-a-b,-a-b-c)
        for i in 1:4, j in 1:4, k in 1:4
            (i==j || i==k || j==k) && continue
            r = 10-i-j-k
            # Reversal of all four gaps preserves the density.
            i < r || continue
            total += 2wa*wb*wc * entropy_density((l[i],l[j],l[k],l[r]))
        end
    end
    total
end

if "--full-volume" in ARGS
    @testset "Total hyperbolic volume" begin
        for n in (8,12,16,20)
            V = hexagon_volume(n)
            println("n = $n, volume = $V, difference = ", V-ENTROPY_VOLUME)
            n == 20 && @test V ≈ ENTROPY_VOLUME atol=1e-6
        end
    end
end

end
