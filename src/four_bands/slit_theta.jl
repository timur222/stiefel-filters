# All theta arguments in this file are in physical coordinates. Write
# Θ(z)=ϑ₁(πz/4 | iH/2). Its periods up to multipliers are 4 and 2iH.
# L₀ is the logarithm of the map from the full rectangle to H, with a
# zero at -1 and pole at 1+iH. Half-period and imaginary transformations
# keep the Fourier sums short and avoid cancellation at the pole.
function _strip_base(w,H)
    x,y = real(w)+1,imag(w)
    swap = H < 2
    if swap
        x,y,H = 2y/H,2x/H,4/H
    end
    invert = y > H/2
    if invert
        x,y = 2-x,H-y
    end
    z = (π/4)*complex(x,y)
    # Divide theta1 by i*q^(1/4)*exp(-iz), q=exp(-πH/2).
    logq = -π*H/2
    a = -expm1(2im*z)
    b = 1.0+0im
    for j in 1:10
        t = 2im*j*z
        u = logq*j*(j+1)
        v = logq*j^2
        a += (isodd(j) ? -1 : 1)*(exp(u-t)-exp(u+t+2im*z))
        b += exp(v-t)+exp(v+t)
        v+2j*imag(z) < -40 && break
    end
    value = 2*(logq/4 + imag(z) + log(abs(a/b)))
    phase = π-2real(z)+2angle(a/b)
    invert && (value = -value)
    xor(invert,swap) && (phase = π-phase)
    complex(value,phase)
end

# The regular part Θ′/Θ - 1/z. The singular Cauchy kernel is integrated
# analytically in the Chebyshev basis, even for points exactly on a bank.
function _strip_psi0(z,H)
    if H < 2
        r = 2/H
        return -π*z/(4H) - im*r*_strip_psi0(-im*r*z,4/H)
    end
    if abs(imag(z))>H
        j = copysign(1.,imag(z))
        t = z-2im*H*j
        return _strip_psi0(t,H) + inv(t)-inv(z)-im*(π/2)*j
    end
    u = (π/4)*z
    v = if abs(u)<0.01
        -(π/4)*u*(1/3+u^2*(1/45+u^2*(2/945+u^2/4725)))
    else
        (π/4)*cot(u)-inv(z)
    end
    # Logarithmic derivative of the Jacobi product. Both bases have
    # modulus ≤ exp(-πH/2) after the reduction above.
    a = exp(-π*H+2im*u)
    b = exp(-π*H-2im*u)
    q = exp(-π*H)
    aa,bb,qq = a,b,q
    for j in 1:16
        v += (π/(2im))*(aa-bb)/(1-qq)
        max(abs2(aa),abs2(bb)) < 1e-36 && break
        aa *= a
        bb *= b
        qq *= q
    end
    v
end

struct _Slit
    side::Int              # -1 or +1
    level::Float64         # paired slits may have fractional levels
    y::Float64
    d::Float64             # signed distance from the mouth to the tip
end

struct _SlitLayer
    cut::_Slit
    nodes::Vector{Float64}
    coeffs::Vector{Float64}
    weights::Vector{Float64}
end

# Inverse Joukowski map on C minus [-1,1]. For points on the cut, bank
# is the sign of the physical vertical displacement, before division by d.
function _slit_q(s,bank)
    if iszero(imag(s)) && abs(real(s))<=1
        t = real(s)
        return complex(t,-bank*sqrt((1-t)*(1+t)))
    end
    inv(s + sqrt(s-1)*sqrt(s+1))
end

function _slit_arguments(w,c,bank)
    z = w-c.side
    lo,hi = z-im*c.y,z+im*c.y
    s = lo/c.d
    if iszero(imag(s)) && abs(real(s)-1)<8eps(Float64)
        s = 1.0+0im
    end
    lo,hi,_slit_q(s,-bank*c.side),_slit_q(hi/c.d,1)
end

function _slit_sum(w,H,layers,bank)
    value = 0.0im
    for layer in layers
        lo,hi,a,b = _slit_arguments(w,layer.cut,bank)
        v = 0.0im
        aa,bb = a,b
        @inbounds for coeff in layer.coeffs
            v += coeff*(aa-bb)
            aa *= a^2
            bb *= b^2
        end
        @inbounds for k in eachindex(layer.nodes)
            x = layer.nodes[k]
            v += layer.weights[k]*(_strip_psi0(lo-x,H)-_strip_psi0(hi-x,H))
        end
        value += v
    end
    value
end

_strip_log(w,H,layers,bank=1) = _strip_base(w,H) + (im*π)*_slit_sum(w,H,layers,bank)

# Extend a slit through its wall by reflection. Its density is odd, so
# there are p unknowns bₘ for modes m=1,3,...,2p-1, with density m*bₘ.
# Integration by parts leaves a smooth theta kernel and two explicit powers.
function _slit_layers(cuts,H,p)
    isempty(cuts) && return _SlitLayer[],0.
    m = 4p
    angles = [(j-0.5)/m for j in 1:m]
    nodes = cospi.(angles)
    B = [sinpi(t)*sinpi((2j-1)*t)/m for t in angles, j in 1:p]
    obs = [complex(c.side+c.d*cospi((j-0.5)/(2p)),c.y) for c in cuts for j in 1:p]
    rhs = [Float64(c.side<0) for c in cuts for _ in 1:p]
    rhs .-= [imag(_strip_base(w,H))/π for w in obs]
    A = zeros(length(obs),length(obs))
    kernel = zeros(length(obs),m)
    for (j,c) in enumerate(cuts)
        block = view(A,:,(j-1)*p+1:j*p)
        for (i,w) in enumerate(obs)
            lo,hi,a,b = _slit_arguments(w,c,1)
            aa,bb = a,b
            for k in 1:p
                block[i,k] = real(aa-bb)
                aa *= a^2
                bb *= b^2
            end
            for k in 1:m
                dx = c.d*nodes[k]
                kernel[i,k] = real(_strip_psi0(lo-dx,H)-_strip_psi0(hi-dx,H))
            end
        end
        mul!(block,kernel,B,c.d,1.)
    end
    coeffs = A \ rhs
    layers = _SlitLayer[]
    for (j,c) in enumerate(cuts)
        b = coeffs[(j-1)*p+1:j*p]
        push!(layers,_SlitLayer(c,c.d.*nodes,b,c.d.*(B*b)))
    end
    # Use nodes interlaced with collocation, including the slit tip.
    err = 0.
    for c in cuts, k in 0:p-1
        w = complex(c.side+c.d*cospi(k/(2p)),c.y)
        err = max(err,abs(imag(_strip_log(w,H,layers))/π-(c.side<0)))
    end
    layers,err
end
