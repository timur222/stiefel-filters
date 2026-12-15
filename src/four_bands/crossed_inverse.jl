# For prescribed working intervals E, the four full walls may be
# longer. The two independent quantization conditions are H₁/T and H₂/T.
_cross_T(g,n) = (g.H[1]+g.H[3])/n

function _cross_counts(g,n,counts)
    if !isnothing(counts)
        length(counts)==4 && all(j->j isa Integer && !(j isa Bool) && 0<j<n,counts) &&
            counts[1]+counts[3]==counts[2]+counts[4]==n ||
            throw(ArgumentError("positive counts must satisfy C1+C3 = C2+C4 = n"))
        return [(Int(counts[1]),Int(counts[2]))]
    end
    # A local search near the untrimmed periods, with a fixed number of modes.
    x,y = g.H[1:2]./_cross_T(g,n)
    near(q) = max(1,floor(Int,q)-1):min(n-1,ceil(Int,q)+1)
    pairs = [(i,j) for i in near(x) for j in near(y)]
    sort!(pairs,by=p->hypot(p[1]-x,p[2]-y))
end

function _cross_mode(g,E,n,mode)
    T = _cross_T(g,n)
    n1,c2 = mode
    tip = _cross_tip(g)
    a = imag(tip)/T
    b = a-(n1-c2)
    _restore_crossed(g.e,E,n1,n-n1,T,real(tip),(a,b),g.order)
end

# Allow two ends to move while fitting the periods. Check containment on
# the final result, since an intermediate Newton step can move an end inward.
function _cross_extend(E,indices,n,mode,order)
    function moved(v)
        e = copy(E)
        for (k,i) in enumerate(indices)
            width = i==1 || i==8 ? E[8]-E[1] : abs(E[i]-E[i+(isodd(i) ? -1 : 1)])
            e[i] += (isodd(i) ? -1 : 1)*width*v[k]
        end
        e
    end
    function residual(v)
        g = _cross_geometry(moved(v),order)
        g.H[1:2]./_cross_T(g,n) .- collect(mode)
    end
    v = zeros(2)
    r = residual(v)
    for _ in 1:30
        norm(r,Inf)<=2e-10 && break
        J = zeros(2,2)
        for k in 1:2
            dv = zeros(2)
            dv[k] = min(1e-5,0.2*minimum(diff(moved(v)))/(E[8]-E[1]))
            J[:,k] = (residual(v+dv)-residual(v-dv))/(2dv[k])
        end
        step = J \ r
        all(isfinite,step) || return nothing
        all(iszero,v) && minimum(step)>=0 && return nothing
        accepted = false
        for j in 0:14
            trial = v - exp2(-j)*step
            minimum(trial)<-0.1 && continue
            try
                rr = residual(trial)
                if norm(rr)<norm(r)
                    v,r = trial,rr
                    accepted = true
                    break
                end
            catch ex
                _recoverable(ex) || rethrow()
            end
        end
        accepted || return nothing
    end
    norm(r,Inf)<1e-8 && minimum(v)>=-1e-8 || return nothing
    g = _cross_geometry(moved(max.(v,0.)),order)
    _cross_mode(g,E,n,mode)
end

"""
    synthesize_crossed(endpoints, n; counts=nothing, order=128)

Find a checked member of the crossed family on four prescribed intervals.
Optional counts are the four full wall lengths in tiles, in real-axis order.
The local search allows restriction at up to two ends of the full walls. It does
not certify a global minimum or nonexistence when the search fails.
"""
function synthesize_crossed(endpoints,n::Integer;counts=nothing,order::Int=128)
    2<=n<2^53 && order>=2 || throw(ArgumentError("expected degree ≥ 2 below 2^53 and order ≥ 2"))
    n = Int(n)
    E = Float64.(collect(endpoints))
    _check_endpoints(E)
    g = _cross_geometry(E,order)
    modes = _cross_counts(g,n,counts)
    q = g.H[1:2]./_cross_T(g,n)
    if norm(q-collect(first(modes)),Inf)<2e-9
        return _cross_mode(g,E,n,first(modes))
    end
    adjacent = [(2,3),(4,5),(6,7),(1,8)]
    other = [(i,j) for i in 1:7 for j in i+1:8 if (i,j) ∉ adjacent]
    for choices in (adjacent,other)
        best = nothing
        for mode in modes, indices in choices
            f = try
                _cross_extend(E,indices,n,mode,order)
            catch ex
                _recoverable(ex) || rethrow()
                nothing
            end
            isnothing(f) && continue
            (isnothing(best) || f.T < best.T) && (best = f)
        end
        isnothing(best) || return best
    end
    throw(GeometryError("no checked crossed filter found for these bands and counts in the local search"))
end
