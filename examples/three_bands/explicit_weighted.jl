using LinearAlgebra
include(joinpath(@__DIR__, "../../src/four_bands/StiefelFourBands.jl"))
using .StiefelFourBands

# The initial map is the equal-ripple Zolotarev fraction. Only Jacobi functions
# of one ordinary rectangle are used to initialize its contact coordinates.
function equal_log_contacts(n, delta)
    S = StiefelFourBands
    k = (1-delta)/(1+delta)
    period = S._zolo_rf(0., k^2, 1.) / S._zolo_rf(0., 4delta/(1+delta)^2, 1.)
    # _weld_outer and _weld_abscissa are the project's standard rectangle map.
    rect = S._weld_outer(n*period/2)
    [Float64(log(S._weld_abscissa(rect, j*period/2))) for j in 0:n]
end

# s and t are logarithms of the absolute contact coordinates on the negative
# and positive sides. Endpoints have multiplicity one, interior contacts two.
function log_product_rows(s, t, loggain, powers)
    n = length(s)-1
    slopes = cumsum(powers)
    baseline = zeros(n+1)
    for j in n:-1:1
        baseline[j] = baseline[j+1] - slopes[j]*(s[j+1]-s[j])
    end
    W, D, D2 = (zeros(n+1) for _ in 1:3)
    A, B = zeros(n+1,n), zeros(n+1,n)
    for i in eachindex(t)
        knot = searchsortedlast(s, t[i])
        value = loggain + baseline[knot] + slopes[knot]*(t[i]-s[knot])
        slope = Float64(slopes[knot])
        curvature = 0.
        for j in eachindex(s)
            gap = t[i]-s[j]
            dec = exp(-abs(gap))
            tail = dec/(1+dec)
            weight = powers[j]
            value += weight*log1p(dec)
            slope += weight*(gap>=0 ? -tail : tail)
            curvature_term = weight*dec/(1+dec)^2
            curvature += curvature_term
            if j <= n
                A[i,j] = weight*(gap>=0 ? tail : 1-tail)
                B[i,j] = -curvature_term
            end
        end
        W[i], D[i], D2[i] = value, slope, curvature
    end
    W, D, D2, A, B
end

function contact_step(s, t, loggain, powers, levels)
    W,D,D2,A,B = log_product_rows(s,t,loggain,powers)
    interior = 2:length(t)-1
    residual = max(norm(W-levels,Inf),norm(D[interior],Inf))
    # Eliminate displacements of the positive stationary points.
    scale = D[interior]./D2[interior]
    A[1,1] += D[1]                 # t[1] and s[1] denote the same endpoint
    A[interior,:] .-= scale .* B[interior,:]
    rhs = levels-W
    rhs[interior] .+= scale .* D[interior]
    change = hcat(A,ones(length(t))) \ rhs
    ds = change[1:end-1]
    dt = (-D[interior]-B[interior,:]*ds)./D2[interior]
    residual, [ds;0.], [ds[1];dt;0.], change[end]
end

"""
    explicit_weighted(n, lower; epsilon=0.1, weights=(1,1,0.5), phase=0)

Direct contact equations for the welding coordinate with the narrower positive
ripple in the lower block. `phase` selects the corner values explicitly. The
function follows that branch from equal ripples and reports failure if Newton's
method cannot resolve it. It does not solve a seam integral equation.
"""
function explicit_weighted(n::Int, lower::Int; epsilon=0.1, weights=(1.,1.,0.5), phase=0)
    1 <= lower < n && phase in (0,1) || throw(ArgumentError("expected 0 < lower < n and phase 0 or 1"))
    length(weights)==3 && all(w->isfinite(w) && w>0,weights) || throw(ArgumentError("expected three finite positive weights"))
    d1,d2,d3 = epsilon ./ weights
    0<d1<1 && 0<d2<=d3 && d1+d3<2 || throw(ArgumentError("expected disjoint ripple intervals with the narrower passband first and 0 < stop ripple < 1"))
    signs = [iseven(j+phase) ? 1 : -1 for j in 0:n]
    powers = 2 .* signs
    powers[1],powers[end] = signs[1],signs[end]
    s = equal_log_contacts(n,d1)
    t = copy(s)
    a,b = -1-d1,-1+d1
    loglevel(y) = log1p((a-b)/(y-a))
    L = loglevel(1-signs[1]*d1) - first(log_product_rows(s,t,0.,powers))[1]
    tolerance = max(1e-13,2e-15*n)
    for fraction in (0.125,0.25,0.5,0.75,1.0)
        levels = [loglevel(1-signs[j+1]*(d1+fraction*((j<lower ? d2 : d3)-d1))) for j in 0:n]
        converged=false
        for iter in 1:24
            err,ds,dt,dL = contact_step(s,t,L,powers,levels)
            if err<=tolerance && max(norm(ds,Inf), norm(dt,Inf), abs(dL)) <= max(1e-12, 2e-14*n)
                converged=true
                break
            end
            accepted=false
            for step in 0:12
                h=2.0^(-step)
                sn,tn,Ln = s+h*ds,t+h*dt,L+h*dL
                if !all(>(0),diff(sn)) || !all(>(0),diff(tn))
                    continue
                end
                W,D = log_product_rows(sn,tn,Ln,powers)
                if max(norm(W-levels,Inf),norm(D[2:end-1],Inf)) < err
                    s,t,L = sn,tn,Ln
                    accepted=true
                    break
                end
            end
            accepted || error("contact continuation stalled at fraction $fraction with residual $err")
        end
        converged || error("contact continuation failed at fraction $fraction")
    end
    (; a,b,lambda=exp(BigFloat(L)), negative_magnitudes=exp.(BigFloat.(s)),
       positive_contacts=exp.(BigFloat.(t)), powers)
end

"""Evaluate the product in the welding coordinate, including stopband contacts."""
function explicit_value(f,z::Number)
    isinf(z) && return f.a+(f.b-f.a)/(1-f.lambda)
    U=f.lambda * one(big(z))
    for (d,e) in zip(f.negative_magnitudes,f.powers)
        factor=z+d
        iszero(factor) && return e>0 ? f.b : f.a
        U *= factor^e
    end
    f.a+(f.b-f.a)/(1-U)
end

if abspath(PROGRAM_FILE)==@__FILE__
    length(ARGS) in (2,3) || error("usage: julia --project=. examples/three_bands/explicit_weighted.jl n lower_tiles [z]")
    f=explicit_weighted(parse(Int,ARGS[1]),parse(Int,ARGS[2]))
    println("k = ",first(f.negative_magnitudes))
    println("R(∞) = ",explicit_value(f,Inf))
    length(ARGS)==3 && println("R(z) = ",explicit_value(f,parse(BigFloat,ARGS[3])))
end
