# Solve for the period matrix and critical points together. The normalization
# v(P)-v(e_{2j}) makes the unknowns at gap j real, even as Ω varies.
function _slit_layout(q,heights,depths,H)
    g = length(heights)
    gaps = filter(!=(q),1:g)
    entries = [(i,j) for i in gaps for j in gaps if i<=j]
    B = 2 .* gaps
    nulls = [_slit_char(g,[a for a in B if a!=i && a!=j]) for i in B for j in B if i<j]
    tips = map(gaps) do j
        A = _slit_labels(g,j,0)
        # Shift the characteristic by the beginning of the gap.
        chars = [_slit_char(g,[2j;filter(!=(i),A)]) for i in A]
        (;j,chars,other=filter(!=(j),gaps))
    end
    n = length(entries)+(g-1)*(2g-3)
    (;g,q,H,gaps,entries,nulls,tips,n,heights,depths)
end

# Initial approximation from the torus obtained by shrinking all slits.
# This is a starting guess, not an accuracy estimate for the final periods.
function _slit_initial(L)
    (;g,q,H,gaps,entries,heights,depths) = L
    P = [(j<q ? 0. : .5)-im*(H-heights[j])/4 for j in 1:g]
    Ω = fill(H/2,1,1)
    odd = ([1],[1])
    function elliptic(z)
        a = _riemann_theta(Ω,[z],odd)
        logabs = log(abs(a.value))+2π*imag(z)^2/H
        (;logabs,deriv=a.gradient[1]/a.value)
    end
    logderiv = log(abs(_riemann_theta(Ω,[0.],odd).gradient[1]))
    x = Float64[]
    for (i,j) in entries
        b = i==j ? logderiv+log(abs(depths[j])/8) : elliptic(P[i]-P[j]).logabs
        push!(x,(elliptic(P[i]+P[j]).logabs-b)/π)
    end
    for j in gaps
        for i in gaps
            a = elliptic(P[j]+P[i]).deriv
            b = i==j ? 0.0im : elliptic(P[j]-P[i]).deriv
            push!(x,(i==j ? .25 : 0.)+imag(a-b)*depths[j]/(8π))
        end
        append!(x,zeros(g-2))
    end
    x
end

function _slit_matrix(L,x)
    Ω = zeros(L.g,L.g)
    Ω[:,L.q] = Ω[L.q,:] = (L.H .- L.heights)/2
    for (a,(i,j)) in enumerate(L.entries)
        Ω[i,j] = Ω[j,i] = x[a]
    end
    Ω
end

# Heat equation: differentiate with respect to the independent entries
# of Ω, with both symmetric off-diagonal entries changing together.
function _slit_heat!(J,row,M,entries)
    for (col,(i,j)) in enumerate(entries)
        J[row,col] = M[i,j]/(i==j ? 4π : 2π)
    end
end

function _slit_residual(L,x,Ω)
    (;g,q,gaps,entries,n) = L
    r,J = zeros(n),zeros(n,n)
    v,t = zeros(g),zeros(g)
    row = 0
    for c in L.nulls
        a = _riemann_moments(Ω,v,c,t)
        row += 1
        r[row] = a.value
        _slit_heat!(J,row,a.hessian,entries)
    end
    offset = length(entries)
    for tip in L.tips
        (;j,chars,other) = tip
        I = offset+1:offset+g-1
        D = offset+g:offset+2g-3
        v[q] = L.depths[j]/4
        v[gaps] = x[I]
        t[j] = 1.
        t[other] = x[D]
        for c in chars
            a = _riemann_moments(Ω,v,c,t)
            r[row+1] = a.value
            r[row+2] = dot(a.gradient,t)
            _slit_heat!(J,row+1,a.hessian,entries)
            _slit_heat!(J,row+2,a.third,entries)
            J[row+1,I] = a.gradient[gaps]
            J[row+2,I] = (a.hessian*t)[gaps]
            J[row+2,D] = a.gradient[other]
            row += 2
        end
        offset += 2g-3
    end
    r,J
end

function _slit_newton(L,x)
    isempty(x) && return (;omega=_slit_matrix(L,x),x,error=0.,steps=0)
    Ω = _slit_matrix(L,x)
    isposdef(Symmetric(Ω)) || return nothing
    r,J = _slit_residual(L,x,Ω)
    for steps in 0:18
        cond(J)<1e13 || return nothing
        correction = J \ r
        error = maximum(abs,r)
        error<=2e-12 && norm(correction,Inf)<=2e-11 &&
            return (;omega=Ω,x,error,steps)
        α = min(1.,.25/norm(correction,Inf))
        accepted = false
        for _ in 1:10
            y = x-α*correction
            M = _slit_matrix(L,y)
            if isposdef(Symmetric(M))
                s,K = _slit_residual(L,y,M)
                if norm(s)<norm(r)
                    x,Ω,r,J = y,M,s,K
                    accepted = true
                    break
                end
            end
            α /= 2
        end
        accepted || return nothing
    end
    nothing
end

function _slit_moduli(q,heights,depths,H,start)
    L = _slit_layout(q,heights,start*depths,H)
    a = _slit_newton(L,_slit_initial(L))
    isnothing(a) && return nothing
    # Continue in a common scale factor if the direct solve did not work.
    # Extrapolate the logarithmic diagonal term as the slits grow.
    s,ds,steps = start,start/2,a.steps
    while s<1
        b = min(1.,s+ds)
        L = _slit_layout(q,heights,b*depths,H)
        x = copy(a.x)
        for (k,(i,j)) in enumerate(L.entries)
            i==j && (x[k]-=log(b/s)/π)
        end
        trial = _slit_newton(L,x)
        if isnothing(trial)
            ds /= 2
            ds>=.002 || return nothing
        else
            a,s,ds = trial,b,1.4ds
            steps += a.steps
        end
    end
    (;a.omega,a.error,steps,unknowns=L.n)
end

"""
    riemann_surface(n, T; left=[], right=[])

Find im*Ω from the rectangle by a simultaneous theta solve for the
hyperelliptic locus and the prescribed critical values. No initial period
matrix, prevertices or boundary integral solve is needed.
"""
function riemann_surface(n::Integer,tau;left=(),right=())
    _,T,H,L,R = _slit_parameters(n,tau,left,right)
    q = length(L)+1
    heights = Float64[reverse(first.(L));0;first.(R)]*T
    depths = Float64[reverse(last.(L));0.;-last.(R)]
    tips = [complex(s*(1-d),m*T) for (s,list) in ((-1,L),(1,R)) for (m,d) in list]
    reason = "period Newton iteration did not converge"
    for start in (1.,.25)
        try
            a = _slit_moduli(q,heights,depths,H,start)
            isnothing(a) && continue
            c = riemann_surface(a.omega,q)
            tip_error = maximum(abs,c.tips-tips;init=0.)
            tip_error<1e-8 || throw(GeometryError("critical value error $tip_error"))
            diagnostics = (;c.diagnostics...,tip_error,system_error=a.error,
                            a.unknowns,a.steps,start)
            return SlitSurface(c.omega,q,c.branch_aj,c.vertices,c.tips,diagnostics)
        catch err
            err isa GeometryError || rethrow()
            reason = err.message
        end
    end
    throw(GeometryError("theta synthesis failed: $reason"))
end
