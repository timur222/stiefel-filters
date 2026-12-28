# Independent Monte Carlo check using 6×6 Haar special unitary matrices.
module HaarMC
using LinearAlgebra, Random
include("genus.jl")

function special_unitary(rng)
    f = qr(randn(rng,ComplexF64,6,6))
    U = Matrix(f.Q) * Diagonal(sign.(diag(f.R)))
    U[:,end] .*= conj(sign(det(U)))
    U
end

function sample_logs(rng)
    θ = angle.(eigvals(special_unitary(rng)))
    # Uniformly mark the first eigenvalue, then use the positive cyclic order.
    α = θ[rand(rng,1:6)]
    θ = sort!(mod.(θ .- α,2pi))
    e = θ[end]
    ntuple(4) do i
        log(sin((θ[i+1]-θ[i])/2))-log(sin((e-θ[i])/2))-log(sin((e-θ[i+1])/2))
    end
end

function check(degrees; samples=20000,seed=2026)
    samples>0 && !isempty(degrees) && all(>(0),degrees) || error("invalid samples or degree")
    chunks = min(samples,64)
    counts = zeros(Int,3,length(degrees),chunks)
    # A fixed number of independent substreams keeps results independent of -t.
    Threads.@threads for k=1:chunks
        rng = Xoshiro(seed+k)
        for _=k:chunks:samples
            logs = sample_logs(rng)
            for (j,n) in enumerate(degrees)
                counts[bandgenus(logs,n),j,k] += 1
            end
        end
    end
    dropdims(sum(counts;dims=3);dims=3) ./ samples
end
end
