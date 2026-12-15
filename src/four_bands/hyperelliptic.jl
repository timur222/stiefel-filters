# The bit at position j-1 represents component j of a characteristic.
_he_bits(s,g) = [(s >> (j-1)) & 1 for j in 1:g]
_he_mask(v) = sum(v[j] << (j-1) for j in eachindex(v))

# Discrete Fourier transform on (Z/2)^g, with no normalization.
function _he_walsh!(values)
    step = 1
    while step<length(values)
        for start in 1:2step:length(values), i in start:start+step-1
            x,y = values[i],values[i+step]
            values[i],values[i+step] = x+y,x-y
        end
        step *= 2
    end
    values
end

"""
    hyperelliptic_report(omega; maxterms=2_000_000)

Numerical test of the even theta constants for the marked real hyperelliptic
locus with period matrix `im*omega`. The branch marking is the one used by
`branch_characteristic`. For `K = [3,5,…,2g+1]`, the even characteristics
`K + [S]` correspond to sets of size g+1, g−3, g−7, …, modulo complementation.
Exactly the first group must be nonzero.

`nulls` and `nonzeros` count required conditions. `max_null_squared` tests all
required zeros via duplication, while `max_null` tests the selected
`local_nulls` directly. `min_nonzero` estimates the smallest magnitude among
the required nonzeros. Very small values can indicate a decomposable period
matrix, a different marking, or a loss of precision near degeneration.
`max_theta_squared` is the squared magnitude of the zero characteristic.
"""
function hyperelliptic_report(omega::AbstractMatrix; maxterms=2_000_000)
    g = size(omega,1)
    g>0 && size(omega,2)==g && isreal(omega) && issymmetric(omega) && all(isfinite,omega) ||
        throw(ArgumentError("expected a finite symmetric real period matrix"))
    2g < 8sizeof(Int)-1 || throw(ArgumentError("too many even characteristics to enumerate"))
    Ω = Matrix{Float64}(omega)
    isposdef(Symmetric(Ω)) || throw(ArgumentError("omega must be positive definite"))
    v = zeros(g)
    K = collect(3:2:2g+1)
    ka,kb = _he_mask.(branch_characteristic(g,K))
    n = 1 << g

    # Theta[α;β](0|iΩ)^2 is the β-th Walsh coefficient of
    # T[σ] T[σ xor α], where T[σ] = theta[σ;0](0|2iΩ).
    doubled = 2Ω
    T = [real(_riemann_theta(doubled,v,(_he_bits(s,g),v);maxterms).value) for s in 0:n-1]
    max_theta_squared = sum(abs2,T)
    roundoff = eps(Float64)*max_theta_squared
    zero_tolerance = eps(Float64)*sqrt(max_theta_squared)
    values = similar(T)
    nulls,nonzeros = 0,0
    max_null_squared,min_nonzero = 0.,Inf
    for alpha in 0:n-1
        for s in 0:n-1
            values[s+1] = T[s+1]*T[xor(s,alpha)+1]
        end
        _he_walsh!(values)
        # Invert the marking, choosing 2g+2 outside S. For membership
        # bits dᵢ of S we have aⱼ=d₂ⱼ xor d₂ⱼ₊₁, bⱼ=d₂ⱼ₊₁ xor (xor_{m>j} aₘ).
        # The bit d₁ is specified by the parity of |S|.
        a = xor(alpha,ka)
        d1 = isodd(g+1+count_ones(a))
        suffix = 0
        for j in 1:g-1
            suffix = xor(suffix,a >> j)
        end
        for beta in 0:n-1
            isodd(count_ones(alpha & beta)) && continue
            odd = xor(beta,kb,suffix)
            sizeS = d1+count_ones(odd)+count_ones(xor(odd,a))
            square = abs(values[beta+1])
            if sizeS==g+1
                nonzeros += 1
                # Resolve cancellation in the duplication identity before
                # reporting a small minimum. Stop at numerical zero.
                if square > 128roundoff
                    min_nonzero = min(min_nonzero,sqrt(square))
                elseif min_nonzero>zero_tolerance
                    c = (_he_bits(alpha,g),_he_bits(beta,g))
                    min_nonzero = min(min_nonzero,abs(_riemann_theta(Ω,v,c;maxterms).value))
                end
            else
                nulls += 1
                max_null_squared = max(max_null_squared,square)
            end
        end
    end

    # At regular marked curves use the g−3 element subsets of the fixed
    # set B to test (g−1)(g−2)/2 equations without squaring their residuals.
    B = 2:2:2g-2
    max_null,local_nulls = 0.,0
    for i in B, j in B
        i<j || continue
        S = [m for m in B if m!=i && m!=j]
        c = branch_characteristic(g,[K;S])
        max_null = max(max_null,abs(_riemann_theta(Ω,v,c;maxterms).value))
        local_nulls += 1
    end
    (; nulls,nonzeros,local_nulls,max_null,max_null_squared,min_nonzero,max_theta_squared)
end
