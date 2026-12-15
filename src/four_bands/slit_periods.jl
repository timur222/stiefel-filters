# The sheet is Y(z)=prod_j sqrt(z-e_j), with principal square roots
# approached from Im z>0. The polynomial basis q_j=prod_{m≠j}(z-e_{2m})
# avoids a monomial moment matrix when several prevertices are close.
function _slit_integrals(e, base, delta, order)
    g = length(e)÷2-1
    nodes,weights = _gauss(order)
    values = zeros(typeof(delta),g)
    products = similar(values)
    a = e[base]
    gap = min(base>1 ? a-e[base-1] : Inf, base<length(e) ? e[base+1]-a : Inf)
    # z=a+delta*t² removes the endpoint singularity. For real delta
    # integrate against |dx|/|Y|, for complex delta against dz/Y.
    scale = delta isa Real ? 2sqrt(abs(delta)) : 2sqrt(delta)
    lo,hi = 0.,min(1.,sqrt(gap)/sqrt(abs(delta)))
    while lo<1
        half = (hi-lo)/2
        for k in eachindex(nodes)
            h = delta*(lo+half*(1+nodes[k]))^2
            denom = one(delta)
            for i in eachindex(e)
                i==base && continue
                d = (a-e[i])+h
                denom *= delta isa Real ? sqrt(abs(d)) : sqrt(d)
            end
            p = half*weights[k]*scale/denom
            for j in 1:g
                products[j] = p
                p *= (a-e[2j])+h
            end
            p = one(delta)
            for j in g:-1:1
                values[j] += products[j]*p
                p *= (a-e[2j])+h
            end
        end
        lo,hi = hi,min(1.,2hi)
    end
    values
end

function _slit_period_basis(e,order)
    g = length(e)÷2-1
    A,B = zeros(g,g),zeros(g+1,g)
    # On a gap (2j,2j+1) the sign of 1/Y is (-1)^(g+1-j).
    # On the preceding wall multiply that sign by -i. The last row
    # of B is the closed sum over all walls and must vanish.
    for i in 1:2g+1
        h = (e[i+1]-e[i])/2
        m = _slit_integrals(e,i,h,order)+_slit_integrals(e,i+1,-h,order)
        j = (i+1)÷2
        m .*= isodd(g+1-j) ? -2 : 2
        if iseven(i)
            A[j,:] = m
        else
            B[j,:] = m
        end
    end
    mix = inv(A)
    periods = cumsum(B,dims=1)*mix
    periods[1:g,:],mix,maximum(abs,periods[end,:])
end

function _slit_monomials(e,g)
    Q = zeros(g,g)
    for j in 1:g
        Q[1,j] = 1
        for m in 1:g
            m==j && continue
            for i in g:-1:2
                Q[i,j] = Q[i-1,j]-e[2m]*Q[i,j]
            end
            Q[1,j] *= -e[2m]
        end
    end
    Q
end

"""Periods iΩ and normalized differentials on the marked real hyperelliptic curve."""
function _slit_periods(f::SlitFilter; order::Int=64)
    e = copy(f.endpoints)
    g = source_genus(f)
    direction = length(f.left)+1
    coarse,_,_ = _slit_period_basis(e,order)
    raw,mix,closure_error = _slit_period_basis(e,2order)
    doubling_error = maximum(abs,raw-coarse)
    symmetry_error = maximum(abs,raw-transpose(raw))
    omega = (raw+transpose(raw))/2
    # The distinguished differential is dU/4. The j-th cumulative
    # imaginary displacement ends at the height of e_{2j}.
    counts = _plot_counts(f)
    counts[direction+1:end] .*= -1
    target = cumsum(counts[1:g]) .* (f.T/2)
    column_error = maximum(abs,omega[:,direction]-target)
    period_error = max(symmetry_error,column_error,doubling_error,closure_error)
    period_error <= 1e-7*max(1.,maximum(abs,omega)) ||
        throw(GeometryError("slit period residual $period_error, check quadrature and endpoint spacing"))
    isposdef(Symmetric(omega)) || throw(GeometryError("slit period matrix is not positive definite"))
    branch_aj = zeros(ComplexF64,2g+2,g)
    for j in 1:g
        branch_aj[2j+1:end,j] .= 0.5
        for i in 2j:2j+1
            branch_aj[i,:] .-= (im/2).*omega[j,:]
        end
    end
    coefficients = _slit_monomials(e,g)*mix
    (; e,omega,coefficients,mix,branch_aj,direction,period_error,
       symmetry_error,column_error,doubling_error,closure_error)
end

"""Abel integral from e₁ on the upper sheet, lifted by the marked branch values."""
function _slit_abel(data,x::Number; order::Int=48)
    z = ComplexF64(x)
    isfinite(z) && imag(z)>=0 || throw(ArgumentError("expected finite Im x ≥ 0"))
    j = argmin(abs.(data.e .- real(z)))
    v = data.branch_aj[j,:]
    z==data.e[j] && return v
    delta = complex(real(z)-data.e[j],abs(imag(z)))
    v + transpose(data.mix)*_slit_integrals(data.e,j,delta,order)
end
