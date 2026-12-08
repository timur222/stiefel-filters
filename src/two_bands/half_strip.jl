module TwoBandHalfStrip

using LinearAlgebra

export two_band_filter, response, turning_points

abstract type AbstractHalfStripFilter end

struct TwoBandFilter{T<:AbstractFloat} <: AbstractHalfStripFilter
    degree::Int
    stop::NTuple{2,Float64}
    pass::NTuple{2,Float64}
    direction::Int                 # Reflection that puts the stop band first
    c::T                           # Canonical pass band [c,d]
    d::T
    k::Int
    nodes::Vector{T}               # artanh(alpha_j) in increasing order
    phase_scales::Vector{T}        # exp(2 nodes[j])
    peaks::Vector{T}               # Maximizers on the stop-band gaps
    loglambda::T
    error_lower::BigFloat
    error_upper::BigFloat
end

bands(f::TwoBandFilter) = (f.stop, f.pass)
orientation(f::TwoBandFilter) = f.direction

function interval(bounds)
    length(bounds) == 2 || throw(ArgumentError("each band needs two endpoints"))
    a, b = Float64.(bounds)
    isfinite(a) && isfinite(b) && a < b ||
        throw(ArgumentError("band endpoints must be finite and increasing"))
    (a, b)
end

# Outside [c,d], y = artanh(u) = log((x-c)/(x-d))/4. This form retains
# the small coordinate at infinity and avoids a difference of square roots.
function exterior_coordinate(x, c, d)
    edge = x < c ? c : d
    dist = abs(x-edge)
    width = d-c
    v = if !isfinite(dist) && isfinite(x)
        log1p((width/2)/abs(x/2-edge/2))
    elseif width > dist
        log(width) - log(dist) + log1p(dist/width)
    else
        log1p(width/dist)
    end
    x < c ? -v/4 : v/4
end

function logtanh(t)
    t = abs(t)
    t < 1 && return log(tanh(t))
    q = exp(-2t)
    log1p(-q) - log1p(q)
end

function potential(y, nodes, k)
    h = k*logtanh(y)
    for v in nodes
        h += logtanh(y-v)
    end
    h
end

kernel_slope(t) = 2/sinh(2t)

function slope(y, nodes, k)
    g = k*kernel_slope(y)
    for v in nodes
        g += kernel_slope(y-v)
    end
    g
end

# go_right is true to the left of the unique root, including for a
# decreasing derivative. Never evaluate at a singular endpoint.
function bisect(go_right, lo, hi, steps=64)
    for _ in 1:steps
        mid = lo + (hi-lo)/2
        (mid == lo || mid == hi) && break
        if go_right(mid)
            lo = mid
        else
            hi = mid
        end
    end
    lo + (hi-lo)/2
end

function gap_peaks(nodes, k, left, right, steps)
    peaks = [left]  # All factors decrease in modulus on the first gap.
    for j in eachindex(nodes)
        hi = j == length(nodes) ? right : nodes[j+1]
        y = if j == length(nodes) && slope(hi, nodes, k) >= 0
            hi
        else
            bisect(t -> slope(t, nodes, k) > 0, nodes[j], hi, steps)
        end
        push!(peaks, y)
    end
    levels = [potential(y, nodes, k) for y in peaks]
    peaks, levels
end

function equalize(p, k, left, right, extra_bits)
    steps = 64 + extra_bits
    tol = ldexp(oftype(left,2e-12), -extra_bits)
    # Each log level sums p+1 terms of the same sign.
    roundoff = max(64, 4*(p+1))*eps(one(left))
    nodes = [left + (right-left)*sinpi((j-0.5)/(2p))^2 for j in 1:p]
    all(>(0), diff([left; nodes; right])) || return nothing
    peaks, levels = gap_peaks(nodes, k, left, right, steps)
    for _ in 1:80
        low, high = extrema(levels)
        isfinite(low) && isfinite(high) || return nothing
        spread = high-low
        spread <= tol + roundoff*abs(low) && return nodes, peaks, levels
        # Envelope theorem: at an interior maximum the y derivative vanishes;
        # an active endpoint is fixed. Only the explicit node derivative remains.
        gradient = [-kernel_slope(y-v) for y in peaks, v in nodes]
        step = try
            diff(gradient; dims=1) \ (-diff(levels))
        catch err
            err isa SingularException || rethrow()
            return nothing
        end
        accepted = false
        for half in 0:48
            trial = nodes .+ ldexp(1.0, -half).*step
            trial == nodes && break
            left < first(trial) && last(trial) < right && all(>(0), diff(trial)) || continue
            newpeaks, newlevels = gap_peaks(trial, k, left, right, steps)
            if maximum(newlevels)-minimum(newlevels) < spread
                nodes, peaks, levels = trial, newpeaks, newlevels
                accepted = true
                break
            end
        end
        accepted || break
    end
    nothing
end

function logcosh(t)
    a = abs(t)
    a < 0.5 ? log1p(2sinh(a/2)^2) : a - log(oftype(a,2)) + log1p(exp(-2a))
end

# With h = log(w0/w1)/2 the positive solution of the balance equation
# has log(lambda) = h-log(L)+asinh(sinh(h)/L). Only this scalar step
# needs extended exponent range to report tiny weighted errors.
function balance(logL, weights)
    w0, w1 = BigFloat.(weights)
    h = log(w0/w1)/2
    ell = BigFloat(logL)
    loglambda = h - ell + asinh(sinh(h)*exp(-ell))
    lambda = exp(loglambda)
    oftype(logL,loglambda), w1*lambda/(1+lambda)
end

function fit(::Type{T}, n, e0, e1, direction, weights, extra_bits=0) where T
    a, b = T.(direction == 1 ? e0 : (-e0[2], -e0[1]))
    c, d = T.(direction == 1 ? e1 : (-e1[2], -e1[1]))
    p = n÷4
    k = n÷2-p
    left, right = exterior_coordinate(b,c,d), exterior_coordinate(a,c,d)
    isfinite(d-a) && isfinite(left) && left < right < 0 || return nothing
    T == Float64 && p > 0 && right-left < 1e-6*abs(left) && return nothing
    solution = equalize(p, k, left, right, extra_bits)
    isnothing(solution) && return nothing
    nodes, peaks, levels = solution
    low, high = extrema(levels)
    loglambda, upper = balance(logcosh(high), weights)
    _, lower = balance(logcosh(low), weights)
    TwoBandFilter(n, e0, e1, direction, c, d, k, nodes, exp.(2 .* nodes),
                  peaks, loglambda, lower, upper)
end

# Peaks of 1/(1+lambda*cos(phi)^2) can have phase width 1/sqrt(lambda).
phase_bits(loglambda) = loglambda <= 0 ? 0 : ceil(Int,loglambda/(2log(oftype(loglambda,2))))

"""Bounded rational minimax filter of exact even degree n, with targets 0 and 1 on stop and pass."""
function two_band_filter(n::Int, stop, pass; weights=(1.0, 1.0))
    n >= 0 && iseven(n) || throw(ArgumentError("the exact degree must be even and nonnegative"))
    e0, e1 = interval(stop), interval(pass)
    length(weights) == 2 && all(w -> isfinite(w) && w > 0, weights) ||
        throw(ArgumentError("both weights must be finite and positive"))
    e0[2] < e1[1] || e1[2] < e0[1] || throw(ArgumentError("the closed bands must be disjoint"))
    direction = e0[2] < e1[1] ? 1 : -1
    f = fit(Float64, n, e0, e1, direction, weights)
    extra = isnothing(f) ? phase_bits(log(BigFloat(weights[1])/weights[2])) : phase_bits(f.loglambda)
    n == 0 && (extra = 0)
    extra <= 12 && !isnothing(f) && return f
    # A narrow stop band can lose all its significant digits in the difference
    # y - node. Allow for both interval widths in the cross-ratio of the ends.
    ends = sort(BigFloat[e0...,e1...])
    lost_bits = ceil(Int,log2((last(ends)-first(ends))/minimum(diff(ends))))
    bits = max(precision(BigFloat), 96 + 2lost_bits + extra)
    f = setprecision(BigFloat,bits) do
        fit(BigFloat, n, e0, e1, direction, weights, extra)
    end
    isnothing(f) && error("Could not equalize the stop-band extrema at $bits bits")
    f
end

function in_working_precision(work, f)
    if f.c isa BigFloat && precision(f.c) != precision(BigFloat)
        return setprecision(work, BigFloat, precision(f.c))
    end
    work()
end

# Phase measured from c. Using both square roots directly keeps narrow
# oscillations near c when the usual angle would round to pi.
function pass_phase(f, leftroot, rightroot)
    phi = 2f.k*atan(leftroot,rightroot)
    for scale in f.phase_scales
        phi += 2atan(leftroot,scale*rightroot)
    end
    phi
end

function response_from_log(f, logabsS)
    t = f.loglambda + 2logabsS
    q = exp(-abs(t))
    t > 0 ? q/(1+q) : 1/(1+q)
end

"""Evaluate the real response on either band, in the gap, or on an exterior ray."""
function response(f::AbstractHalfStripFilter, x::Real)
    isnan(x) && throw(DomainError(x))
    in_working_precision(f) do
        f.degree == 0 && return response_from_log(f, zero(f.c))
        isinf(x) && return zero(f.c)
        t = orientation(f)*oftype(f.c,x)
        if f.c <= t <= f.d
            (t == f.c || t == f.d) && return response_from_log(f, zero(f.c))
            phi = pass_phase(f, sqrt(t-f.c), sqrt(f.d-t))
            return response_from_log(f, log(abs(cospi(phi/oftype(phi,pi)))))
        end
        y = exterior_coordinate(t, f.c, f.d)
        response_from_log(f, logcosh(potential(y, f.nodes, f.k)))
    end
end

"""All finite real turning points and band endpoints for sampling the plotted curve."""
function turning_points(f::AbstractHalfStripFilter)
    in_working_precision(() -> _turning_points(f), f)
end

function exterior_argument(f, y)
    q = exp(-2abs(y))
    offset = ((f.d-f.c)*q)*q/(-expm1(-4abs(y)))
    orientation(f)*(y < 0 ? f.c-offset : f.d+offset)
end

function exterior_peaks(f::TwoBandFilter)
    if !isempty(f.nodes)
        # The stationary point between the last node and infinity can be
        # outside the prescribed stop band. Include it on the full real graph.
        lastpeak = bisect(t -> slope(t, f.nodes, f.k) > 0, last(f.nodes), zero(f.c))
        return [f.peaks[2:end-1]; lastpeak]
    end
    empty(f.nodes)
end

function _turning_points(f)
    points = [(oftype(f.c,x), response(f,x)) for band in bands(f) for x in band]
    f.degree == 0 && return sort!(points)
    for v in f.nodes
        iszero(v) || push!(points, (exterior_argument(f,v), zero(f.c)))
    end
    for y in exterior_peaks(f)
        push!(points, (exterior_argument(f,y), response_from_log(f, logcosh(potential(y, f.nodes, f.k)))))
    end
    # Invert phase in v = log(sqrt((x-c)/(d-x))). The brackets cover the
    # first and last half-period even for a cluster extremely close to c.
    margin = log(oftype(f.c,2)*f.degree)
    vmin = 2minimum(f.nodes; init=zero(f.c)) - margin
    vmax = 2maximum(f.nodes; init=zero(f.c)) + margin
    phase(v) = v < 0 ? pass_phase(f,exp(v),one(v)) : pass_phase(f,one(v),exp(-v))
    steps = 64 + phase_bits(f.loglambda)
    for j in 1:f.degree-1
        target = j*(oftype(f.c,pi)/2)
        v = bisect(t -> phase(t) < target, vmin, vmax, steps)
        q = exp(-abs(v))
        offset = ((f.d-f.c)*q)*q/(1+q*q)
        t = v < 0 ? f.c + offset : f.d - offset
        push!(points, (orientation(f)*t, isodd(j) ? 1.0 : response_from_log(f,0.0)))
    end
    sort!(points; by=first)
end

end
