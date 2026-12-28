# Genus of the minimax solution for two positive bands and one negative band.
# See docs/volumes-genus.md. All differences of original points stay in logs.
@inline _bgplus(x, y) = max(x,y)+log1p(exp(-abs(x-y)))
@inline _bgsoft(x) = max(x,0.)+log1p(exp(-abs(x)))

# X lies to the right of sqrt(A*D) iff (X-A)*X > A*(D-X).
# Inputs are log(A), log(X-A), log(D-X).
@inline _bgmid(a, l, r) = (l-r)+_bgsoft(l-a)

const _BG_GAUSS = (
    (0.09501250983763744,0.1894506104550685),
    (0.2816035507792589, 0.1826034150449236),
    (0.4580167776572274, 0.1691565193950025),
    (0.6178762444026438, 0.1495959888165767),
    (0.7554044083550030, 0.1246289712555339),
    (0.8656312023878318, 0.0951585116824928),
    (0.9445750230732326, 0.0622535239386479),
    (0.9894009349916499, 0.0271524594117541))

# Integrate the normalized logistic kernels F1, F3 simultaneously. On a
# panel centred at s, F1(s+t)/F1(s) = sqrt(exp(t)/prod(q_i+p_i*exp(t))).
function _bgpanels(r::NTuple{N,Float64}, lo, hi) where N
    hi <= lo && return (0.,0.)
    count = ceil(Int, (hi-lo)/7.0)
    h = (hi-lo)/(2count)
    m0 = m1 = 0.
    for j in 1:count
        s = lo+(2j-1)*h
        t = ntuple(i->exp(-abs(s-r[i])), Val(N))
        p = ntuple(i->(s>=r[i] ? 1. : t[i])/(1+t[i]), Val(N))
        q = ntuple(i->(s>=r[i] ? t[i] : 1.)/(1+t[i]), Val(N))
        a = b = 0.
        for (x,w) in _BG_GAUSS
            z = exp(h*x)
            iz = 1/z
            u = v = 1.
            @inbounds for k in 1:N
                u *= muladd(p[k],z,q[k])
                v *= muladd(p[k],iz,q[k])
            end
            fp, fm = sqrt(z/u), sqrt(iz/v)
            a += w*(fp+fm)
            b += w*muladd(z,fp,iz*fm)
        end
        if N == 4
            m0 += sqrt(p[1]*q[2]*q[3]*q[4])*a
            m1 += sqrt(p[1]*p[2]*p[3]*q[4])*b
        else
            m0 += sqrt(p[1]*q[2])*a
        end
    end
    (h*m0, h*m1)
end

# Keep windows of radius 60 about the sorted transitions. On parts of long
# gaps outside these windows each normalized kernel equals 0 or 1 to 1e-12.
function _bgmoments(r::NTuple{N,Float64}, stop=Inf) where N
    lo = r[1]-60
    a = b = 0.
    for j in 1:N
        hi = min(stop,r[j]+60)
        if j==N || hi==stop || r[j+1]>hi+60
            u,v = _bgpanels(r,lo,hi)
            a += u
            b += v
            (j==N || hi==stop) && break
            lo = min(stop,r[j+1]-60)
            j==1 && (a += lo-hi)
            j==3 && (b += lo-hi)
            lo==stop && break
        end
    end
    a,b
end

# On [L,R], p_i=log|L-u_i| and q_i=log|R-u_i| for the other three
# branch points. The returned logs include the factors removed in F1,F3.
function _bginterval(p, q, stop=Inf)
    u,v,w = p .- q
    a,b = minmax(u,v)
    c,d = minmax(w,0.)
    k,l = minmax(max(a,c),min(b,d))
    r = (min(a,c), k,l,max(b,d))
    j0,j1 = _bgmoments(r,stop)
    base = -0.5*(sum(q)+r[4])
    log(j0)+base-0.5*(k+l), log(j1)+base
end

# Flux on [A,B] and [C,D], optionally also the piece [C,X], with
# stop=log((X-C)/(D-X)). Inputs are log(A), log(B-A), log(C-B), log(D-C).
function _bgflux(a,l,g,r,stop=Inf)
    b = _bgplus(a,l)
    c = _bgplus(b,g)
    d = _bgplus(c,r)
    ca,db = _bgplus(l,g),_bgplus(g,r)
    da = _bgplus(l,db)
    j0,j1 = _bginterval((b,l,db),(c,ca,r))
    # ξ in (B,C) equalizes the potentials of both positive plates.
    xb = g-_bgsoft(j0-j1)
    cx = g-_bgsoft(j1-j0)
    u,v = _bginterval((a,ca,da),(b,g,db))
    left = _bgplus(u+_bgplus(l,xb),v+xb)
    p,q = (c,ca,g),(d,da,db)
    u,v = _bginterval(p,q)
    right = _bgplus(u+cx,v+_bgplus(r,cx))
    total = _bgplus(left,right)
    if stop==Inf
        return exp(left-total), exp(right-total)
    end
    u,v = _bginterval(p,q,stop)
    # An empty partial quadrature gives log(0) for both coefficients.
    lost = (u == -Inf && v == -Inf) ? -Inf : _bgplus(u+cx,v+_bgplus(r,cx))
    exp(left-total),exp(lost-total)
end

# The uncut positive interval [A,D]. Compute both endpoint phases with
# respect to the nearest outside endpoint to avoid 1 minus a small number.
function _bgphase(a,l,g,r,n)
    width = _bgsoft(_bgplus(l,_bgplus(g,r))-a)
    knots = (-width,0.)
    h = n/first(_bgmoments(knots))
    tl = l-_bgplus(g,r)
    tr = _bgplus(l,g)-r
    first(_bgmoments(knots,tl))*h, first(_bgmoments(knots,-width-tr))*h
end

# Anchor the slit at the left endpoint of the omitted interval. The heights
# of the two slits are compared with integers in units of one tile.
function _bgside(a,l,g,r,n,m,phase)
    (m<1 || m>=n || phase>=m) && return false
    m==n-1 && return true
    lo,hi = min(l-g,0.)-36, max(g-r,0.)+36
    for _ in 1:64
        t = (lo+hi)/2
        gap = g-_bgsoft(-t)
        excess = g-_bgsoft(t)
        height,lost = _bgflux(a,l,gap,_bgplus(r,excess),excess-r)
        # As t increases, height increases while lost decreases. Test
        # lost <= 1 at n*height == m without solving beyond this precision.
        if n*height <= m
            n*lost <= 1 && return true
            lo = t
        else
            n*lost > 1 && return false
            hi = t
        end
    end
    # At the common boundary the second extremum is still a contact.
    true
end

"""
    bandgenus(logs, n::Int)::Int

Genus of a real rational minimax approximant of degree at most n (n≥1).
For x₁<⋯<x₅ and x₆=∞ the target is −1 on [−∞,x₁] and +1 on
[x₂,x₃] and [x₄,x₅]. Pass the four natural logarithms of xᵢ₊₁−xᵢ.
This is a floating-point phase classifier, not an interval certificate.
"""
function bandgenus(logs,n::Int)::Int
    length(logs)==4 && all(isfinite,logs) ||
        throw(ArgumentError("expected four finite log gaps"))
    n>=1 || throw(ArgumentError("expected n ≥ 1"))
    n==1 && return 1
    a,l,g,r = Float64.(Tuple(logs))
    if n==2
        return _bgmid(a,l,_bgplus(g,r))<0 && _bgmid(a,_bgplus(l,g),r)>0 ? 2 : 1
    end
    scale = max(a,l,g,r)
    a,l,g,r = a-scale,l-scale,g-scale,r-scale
    left,right = _bgphase(a,l,g,r,n)
    # No interior alternation point of the two-band optimum was removed.
    phase_tol = 2e-10
    floor(Int,left+phase_tol)+floor(Int,right+phase_tol)>=n-1 && return 1
    hl,hr = _bgflux(a,l,g,r)
    m = round(Int,n*hl)
    0<m<n && abs(n*hl-m)<=phase_tol && return 2
    _bgside(a,l,g,r,n,floor(Int,n*hl),left) && return 2
    # Projective reflection x ↦ 1/x swaps the two positive intervals.
    b = _bgplus(a,l)
    c = _bgplus(b,g)
    d = _bgplus(c,r)
    _bgside(0.,r-c,g-b+(d-c),l-a+(d-b),n,floor(Int,n*hr),right) ? 2 : 3
end
