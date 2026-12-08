isdefined(@__MODULE__, :TwoBandHalfStrip) || include("../two_bands/half_strip.jl")

module ThreeBandHalfStrip

using LinearAlgebra
import ..TwoBandHalfStrip as H
using ..TwoBandHalfStrip: response, turning_points
export three_band_filter, response, turning_points, welding_coordinate, welding_slits

struct ThreeBandFilter{T<:AbstractFloat} <: H.AbstractHalfStripFilter
    degree::Int
    bands::NTuple{3,NTuple{2,Float64}}
    c::T
    d::T
    k::Int
    nodes::Vector{T}            # Free positions in y = artanh(u), including a possible zero
    phase_scales::Vector{T}
    loglambda::T
    error_lower::BigFloat
    error_upper::BigFloat
end

H.bands(f::ThreeBandFilter) = f.bands
H.orientation(::ThreeBandFilter) = 1

function H.exterior_peaks(f::ThreeBandFilter)
    zeros = sort!(unique([f.nodes; zero(f.c)]))
    [H.bisect(t -> H.slope(t,f.nodes,f.k) > 0, zeros[j], zeros[j+1]) for j in 1:length(zeros)-1]
end

"""Conformal coordinate W of a point in the upper half-plane. The real response continues as 1/(1+lambda*cosh(W)^2)."""
function welding_coordinate(f::ThreeBandFilter, z::Number)
    f.degree > 0 || throw(ArgumentError("the constant filter has no strip"))
    isfinite(z) && imag(z) > 0 || throw(DomainError(z,"W requires a finite point with Im(z) > 0"))
    H.in_working_precision(f) do
        width = f.d-f.c
        # y = artanh(u). The log difference has imaginary part in (-pi,0);
        # log1p preserves this coordinate for large |z|.
        y = if abs(z-f.d) > 2width
            log1p(width/(z-f.d))/4
        else
            (log(z-f.c)-log(z-f.d))/4
        end
        w = -f.k*log(tanh(y))
        for node in f.nodes
            w -= log(tanh(y-node))
        end
        w
    end
end

"""Starts of the horizontal cuts in W. Each ray has Re(W) >= start and Im(W) = level*pi."""
function welding_slits(f::ThreeBandFilter)
    H.in_working_precision(f) do
        [ (level=count(>(y),f.nodes) + (y < 0 ? f.k : 0), start=-H.potential(y,f.nodes,f.k))
          for y in reverse(H.exterior_peaks(f)) ]
    end
end

struct StopPeak{T}
    position::T
    potential::T               # log|B| at the maximum
    score::T                   # log(lambda) after balancing against the middle band
    derivative::T              # d(score)/d(potential)
    band::Int                  # Index in the two stop intervals
end

function peak_on_band(lo, hi, leftnode, rightnode, nodes, k, steps)
    lo != leftnode && H.slope(lo,nodes,k) <= 0 && return lo
    hi != rightnode && H.slope(hi,nodes,k) >= 0 && return hi
    H.bisect(t -> H.slope(t,nodes,k) > 0, lo, hi, steps)
end

# The largest balanced lambda wins even when a gap intersects both bands.
function gap_peaks(nodes, k, stops, ratios, steps)
    T = eltype(nodes)
    peaks = StopPeak{T}[]
    equal_weights = ratios[1] == ratios[2]
    for i in 1:length(nodes)+1
        left = i == 1 ? T(-Inf) : nodes[i-1]
        right = i > length(nodes) ? T(Inf) : nodes[i]
        best = nothing
        for side in 1:2
            lo, hi = max(left,stops[side][1]), min(right,stops[side][2])
            lo < hi || continue
            y = peak_on_band(lo,hi,left,right,nodes,k,steps)
            h = H.potential(y,nodes,k)
            isfinite(h) || continue
            if equal_weights
                score, derivative = h, one(T)  # Common strictly increasing reparameterization
            else
                ell = H.logcosh(h)
                r = ratios[side]
                z = sinh(r)*exp(-ell)
                t = asinh(z)
                score = r - ell + t
                derivative = -tanh(h)*exp(t)/hypot(one(T),z)
            end
            if isnothing(best) || score > best.score
                best = StopPeak(y,h,score,derivative,side)
            end
        end
        isnothing(best) && return nothing
        push!(peaks,best)
    end
    peaks
end

function initial_nodes(interval, n)
    a,b = interval
    [a + (b-a)*sinpi((j-0.5)/(2n))^2 for j in 1:n]
end

function newton(nodes, k, stops, ratios, symmetric, extra)
    steps = 64 + extra
    symmetric && (nodes = (nodes .- reverse(nodes))./2)
    peaks = gap_peaks(nodes,k,stops,ratios,steps)
    tol = ldexp(oftype(first(stops[1]),2e-12),-extra)
    roundoff = max(64,4*(length(nodes)+1))*eps(one(eltype(nodes)))
    for _ in 1:80
        isnothing(peaks) && return nothing
        scores = [p.score for p in peaks]
        low, high = extrema(scores)
        spread = high-low
        spread <= tol + roundoff*max(abs(low),abs(high)) && return nodes, peaks
        # A peak is stationary or sits at a fixed band endpoint. Its position
        # therefore drops out when differentiating its height with respect to a node.
        jac = [-p.derivative*H.kernel_slope(p.position-v) for p in peaks, v in nodes]
        all(isfinite,jac) || return nothing
        delta = try
            diff(jac; dims=1) \ (-diff(scores))
        catch err
            err isa SingularException || rethrow()
            return nothing
        end
        accepted = false
        for half in 0:50
            trial = nodes .+ ldexp(1.0,-half).*delta
            symmetric && (trial = (trial .- reverse(trial))./2)
            trial == nodes && break
            stops[1][1] < first(trial) && last(trial) < stops[2][2] &&
                all(>(0),diff(trial)) || continue
            candidate = gap_peaks(trial,k,stops,ratios,steps)
            isnothing(candidate) && continue
            a,b = extrema(p -> p.score,candidate)
            if b-a < spread
                nodes, peaks = trial, candidate
                accepted = true
                break
            end
        end
        accepted || break
    end
    nothing
end

function solve_nodes(p, k, stops, ratios, symmetric, extra)
    left, right = stops
    if symmetric
        half = initial_nodes(left,p÷2)
        v = isodd(p) ? [half; zero(first(left)); -reverse(half)] : [half; -reverse(half)]
        return newton(v,k,stops,ratios,true,extra)
    end
    # Estimate a starting allocation using the scale of a factor inside each
    # band and across the gap. The iteration can move a node across infinity.
    cl = H.logtanh((left[2]-left[1])/4)
    cr = H.logtanh((right[2]-right[1])/4)
    cross = H.logtanh(sum(left)/2-sum(right)/2)
    bias = k*(H.logtanh(left[1])-H.logtanh(right[2])) + ratios[1]-ratios[2]
    m = (bias + p*(cross-cr))/(2cross-cl-cr)
    start = isfinite(m) ? round(Int,clamp(m,0,p)) : p÷2
    for count_left in sort(0:p; by=j -> abs(j-start))
        v = [initial_nodes(left,count_left); initial_nodes(right,p-count_left)]
        solution = newton(v,k,stops,ratios,false,extra)
        !isnothing(solution) && return solution
    end
    nothing
end

function fit(::Type{T}, n, bands, weights, symmetric, extra=0) where T
    (a,b),(c,d),(e,f) = map(q -> T.(q),bands)
    stops = ((H.exterior_coordinate(b,c,d),H.exterior_coordinate(a,c,d)),
             (H.exterior_coordinate(f,c,d),H.exterior_coordinate(e,c,d)))
    ratios = ((log(T(weights[1]))-log(T(weights[2])))/2,
              (log(T(weights[3]))-log(T(weights[2])))/2)
    all(isfinite,ratios) || return nothing
    all(s -> all(isfinite,s) && s[1] < s[2],stops) && stops[1][2] < 0 < stops[2][1] || return nothing
    if T == Float64 && (!isfinite(f-a) || maximum(abs,ratios)>300 ||
            any(s -> s[2]-s[1] < 1e-6*max(abs.(s)...) || maximum(abs,s)>250,stops))
        return nothing
    end
    p = n÷4
    k = n÷2-p
    solution = solve_nodes(p,k,stops,ratios,symmetric,extra)
    isnothing(solution) && return nothing
    nodes, peaks = solution
    # The upper endpoint is the actual error of the returned filter. The
    # alternating-contact argument bounds the optimum below by the lower one.
    balanced = [H.balance(H.logcosh(q.potential),(weights[2q.band-1],weights[2])) for q in peaks]
    loglambda, upper = argmax(first,balanced)
    _, lower = argmin(first,balanced)
    ThreeBandFilter(n,bands,c,d,k,nodes,exp.(2 .* nodes),loglambda,lower,upper)
end

"""Bounded minimax response for three ordered bands with targets (0,1,0) and positive weights."""
function three_band_filter(n::Int, stop_left, pass, stop_right; weights=(1,1,1))
    n >= 0 && iseven(n) || throw(ArgumentError("the exact degree must be even and nonnegative"))
    bands = map(H.interval,(stop_left,pass,stop_right))
    bands[1][2] < bands[2][1] && bands[2][2] < bands[3][1] ||
        throw(ArgumentError("supply three disjoint closed intervals in increasing order"))
    length(weights) == 3 && all(w -> isfinite(w) && w > 0, weights) ||
        throw(ArgumentError("supply three finite positive weights"))
    ends = BigFloat[x for q in bands for x in q]
    center = ends[3]+ends[4]
    symmetric = weights[1] == weights[3] && ends[1]+ends[6] == center && ends[2]+ends[5] == center
    f = fit(Float64,n,bands,weights,symmetric)
    extra = isnothing(f) ? H.phase_bits(log(BigFloat(max(weights[1],weights[3]))/weights[2])) : H.phase_bits(f.loglambda)
    n == 0 && (extra = 0)
    !isnothing(f) && extra <= 12 && return f
    lost = ceil(Int,log2((last(ends)-first(ends))/minimum(diff(ends))))
    bits = max(precision(BigFloat),96+2lost+extra)
    f = setprecision(BigFloat,bits) do
        fit(BigFloat,n,bands,weights,symmetric,extra)
    end
    isnothing(f) && error("Could not equalize the stop-band extrema at $bits bits")
    f
end

end
