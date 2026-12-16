# A port is one copy of a horizontal slit. The two copies of a seam
# share an id and one set of unknowns, with opposite signs.
struct _Port
    id::Int
    peer::Int                  # zero for a free slit
    cut::_Slit
end

struct _Sheet
    H::Float64
    shift::Int                 # global ordinate = local ordinate + shift*T
    ports::Vector{_Port}
end

const _GlueSpec = Tuple{Int,Symbol,Float64,Float64,Int,Float64}
const _CutSpec = Tuple{Int,Symbol,Int,Float64}

function _glue_data(n,T,glues,cuts)
    validint(k) = k isa Integer && !(k isa Bool) && 0<k<2^53
    validint(n) || throw(ArgumentError("expected a positive root size below 2^53"))
    sizes = [Int(n)]
    G,C = _GlueSpec[],_CutSpec[]
    sheets = [_Sheet(n*T,0,_Port[])]
    degree = Int(n)
    function port(i,s,m,d,id,other)
        validint(i) && i<=length(sheets) || throw(ArgumentError("unknown sheet $i"))
        s in (:left,:right) || throw(ArgumentError("use :left or :right"))
        side = s==:left ? -1 : 1
        m isa Real && !(m isa Bool) && 0<Float64(m)<sizes[i] ||
            throw(ArgumentError("slit level outside sheet $i"))
        d isa Real && !(d isa Bool) && 0<Float64(d)<2 ||
            throw(ArgumentError("slit depth must be in (0,2)"))
        y = Float64(m)*T
        for p in sheets[i].ports
            a = p.cut
            abs(a.y-y) > 16eps(max(a.y,y)) && continue
            a.side!=side || throw(ArgumentError("two slits on sheet $i on the same side at level $m"))
            abs(a.d)+d<2 || throw(ArgumentError("opposing slits touch or overlap on sheet $i at level $m"))
        end
        push!(sheets[i].ports,_Port(id,other,_Slit(side,m,y,-side*Float64(d))))
    end
    for g in glues
        length(g)==6 || throw(ArgumentError("expected (parent, side, level, depth, child size, child level)"))
        i,s,a,d,k,b = g
        validint(k) && degree+Int(k)<2^53 || throw(ArgumentError("invalid sheet size or total degree"))
        degree += Int(k)
        j = length(sheets)+1
        port(i,s,a,d,j-1,j)
        b isa Real && !(b isa Bool) && 0<Float64(b)<k || throw(ArgumentError("slit level outside sheet $j"))
        a,b = Float64(a),Float64(b)
        δ = round(Int,a-b)
        abs(a-b-δ)<=min(1e-8,16eps(max(a,b,1.))) ||
            throw(ArgumentError("glued slit levels must differ by an integer number of tiles"))
        push!(sizes,k)
        push!(sheets,_Sheet(k*T,sheets[i].shift+δ,_Port[]))
        port(j,s,b,d,j-1,i)
        push!(G,(i,s,a,d,k,b))
    end
    isfinite(degree*T) && T>0 || throw(ArgumentError("unresolved rectangle heights"))
    for c in cuts
        length(c)==4 || throw(ArgumentError("expected (sheet, side, level, depth)"))
        i,s,m,d = c
        validint(m) || throw(ArgumentError("free slit levels must be integers"))
        port(i,s,m,d,length(sheets)+length(C),0)
        push!(C,(i,s,m,d))
    end
    sizes,G,C,sheets
end

# Compute a basis of g Abel differentials directly on the rectangle tree.
# Each sheet has one real constant derivative. Each free slit or pair has
# one independent imaginary Chebyshev coefficient of index zero. These
# give r+c+(r-1)=g right hand sides. No prevertices are needed.
struct _GlueLayer
    cut::_Slit
    nodes::Vector{Float64}
    coeffs::Matrix{ComplexF64}   # row k+1: coefficient of T_k
    weights::Matrix{ComplexF64}
end

struct _GlueMap
    sheet::_Sheet
    constant::Vector{Float64}
    layers::Vector{_GlueLayer}
    offset::Vector{ComplexF64}
end

# Primitive of q^k/(d*sqrt(s^2-1)) with q=s-sqrt(s^2-1). The physically
# relevant half of each reflected cut has Re(s) >= 0. Use the same branch
# of log q throughout it. Horizontal images have conjugate coefficients.
function _glue_primitive(M,w,bank)
    H = M.sheet.H
    v = M.offset + w*M.constant
    for l in M.layers
        lo,hi,a,b = _slit_arguments(w,l.cut,bank)
        u,t = -log(a),-log(b)
        aa,bb = a,b
        for k in axes(l.coeffs,1)
            @inbounds for j in eachindex(v)
                c = l.coeffs[k,j]
                v[j] += c*u+conj(c)*t
            end
            u,t = -aa/k,-bb/k
            aa *= a
            bb *= b
        end
        for k in eachindex(l.nodes)
            x = l.nodes[k]
            u = _glue_psi_primitive(lo-x,H)
            t = _glue_psi_primitive(hi-x,H)
            @inbounds for j in eachindex(v)
                c = l.weights[k,j]
                v[j] += c*u+conj(c)*t
            end
        end
    end
    v
end

# Vertical reflection forces even coefficients to be imaginary and odd
# ones real. A free slit uses only even modes so the derivative jump is
# real. Opposite copies of a seam share all modes with opposite signs.
function _glue_layers(sheets,p)
    r = length(sheets)
    N = p*sum(length(S.ports) for S in sheets)
    g = N÷p+1
    A,rhs = zeros(N,N),zeros(N,g)
    m = 4p
    θ = [(j-.5)/m for j in 1:m]
    nodes = cospi.(θ)
    B = [cospi(k*u)/m for u in θ, k in 0:2p]
    obs = [(j-.5)/(2p) for j in 1:p]
    start(id) = p*(id-1+min(id-1,r-1))
    function columns(P,i)
        ks = P.peer==0 ? (0:2:2p) : (0:1:2p)
        s = 0<P.peer<i ? -1. : 1.
        ks,[iseven(k) ? s*im : complex(s) for k in ks]
    end
    for (i,S) in enumerate(sheets), Q in S.ports
        base = start(Q.id)
        sign = 0<Q.peer<i ? -1 : 1
        q = Q.cut
        W = [complex(q.side+q.d*cospi(t),q.y) for t in obs]
        Q.peer!=0 && (rhs[base+p+1:base+2p,i] .-= sign)
        K,L = zeros(ComplexF64,p,m),zeros(ComplexF64,p,m)
        for P in S.ports
            c = P.cut
            ks,scales = columns(P,i)
            M = Matrix{ComplexF64}(undef,p,length(ks))
            for (j,w) in enumerate(W)
                lo,hi,a,b = _slit_arguments(w,c,1)
                # The average Cauchy kernel on its own cut is -U_{k-1}/d.
                u = 2a/(c.d*(1-a*a))
                t = 2b/(c.d*(1-b*b))
                for h in eachindex(ks)
                    v = P.id==Q.id ? -sinpi(ks[h]*obs[j])/(c.d*sinpi(obs[j])) : u
                    M[j,h] = scales[h]*v+conj(scales[h])*t
                    u *= P.peer==0 ? a*a : a
                    t *= P.peer==0 ? b*b : b
                end
                for k in 1:m
                    x = c.d*nodes[k]
                    K[j,k] = _strip_psi0(lo-x,S.H)
                    L[j,k] = _strip_psi0(hi-x,S.H)
                end
            end
            D = B[:,ks.+1] .* transpose(scales)
            mul!(M,K,D,1.,1.)
            mul!(M,L,conj.(D),1.,1.)
            for h in axes(M,2), j in 1:p
                block,col,factor = h==1 ? (rhs,r+P.id,-sign) : (A,start(P.id)+h-1,sign)
                block[base+j,col] += factor*imag(M[j,h])
                Q.peer==0 || (block[base+p+j,col] += factor*real(M[j,h]))
            end
        end
    end
    x = A \ rhs
    maps = _GlueMap[]
    for (i,S) in enumerate(sheets)
        layers = _GlueLayer[]
        for P in S.ports
            ks,scales = columns(P,i)
            c = P.cut
            coeff = zeros(ComplexF64,2p+1,g)
            coeff[1,r+P.id] = scales[1]
            coeff[ks[2:end].+1,:] = scales[2:end] .* x[start(P.id).+(1:length(ks)-1),:]
            push!(layers,_GlueLayer(c,c.d.*nodes,coeff,B*coeff))
        end
        constant = zeros(g)
        constant[i] = 1.
        M = _GlueMap(S,constant,layers,zeros(ComplexF64,g))
        # Fix constants at the first corner and then along the tree.
        if i==1
            M.offset .-= _glue_primitive(M,complex(-1.,S.H),1)
        else
            child = only(t for t in S.ports if 0<t.peer<i)
            parent = maps[child.peer]
            a = only(t.cut for t in parent.sheet.ports if t.peer==i)
            b = child.cut
            M.offset .= _glue_primitive(parent,complex(a.side,a.y),1) -
                        _glue_primitive(M,complex(b.side,b.y),-1)
        end
        push!(maps,M)
    end
    maps
end
