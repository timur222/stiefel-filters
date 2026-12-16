# A single-valued primitive of _strip_psi0 for |Re z|<4, |Im z|<2H.
# Up to a constant this is log(Θ(z)/z). In the Jacobi product, take the
# logarithm of each factor separately to avoid spurious multiples of 2πi.
function _glue_psi_primitive(z,H)
    x,y = abs(real(z)),abs(imag(z))
    # Evenness and conjugation reduce the argument to the first quadrant.
    # For thin rectangles use F(z,H) = F(-2iz/H,4/H) - πz²/(8H).
    thin = H < 2
    a,b,h = thin ? (y,x,H) : (x,y,2.)
    u = complex((π/2)*(a/h),(π/2)*(b/h))
    # Reduce 2Re u modulo 2π *before* multiplying by π, even near a zero.
    phase = π*((a<=h ? a : a-2h)/h)
    if abs(u)<0.01
        t = u*u
        v = -t*(1/6+t*(1/180+t*(1/2835+t/37800)))
        thin && (v += complex((π/8)*(y*(y/H)-x*(x/H)),(π/4)*x*(y/H)))
    else
        # log(sin u/u) via i exp(-iu)(1-exp(2iu))/(2u).
        # Combine Im u and the modular quadratic before subtraction at x≈4.
        linear = thin ? (π/8)*(x*(4-x)/H+y*(y/H)) : imag(u)
        angle = π/2-real(u)-atan(b,a)+(thin ? (π/4)*x*(y/H) : 0.)
        logsize = log(hypot(a,b))-log(h)+log(π)
        v = complex(linear-logsize,angle)+log(-expm1(complex(-2imag(u),phase)))
    end
    # The first image can be arbitrarily close even for very large H.
    near = π*(thin ? (4-x)/H : H-y/2)
    step = π*(thin ? 4/H : H)
    far = step+2imag(u)
    while near<40
        v += log(-expm1(complex(-near,-phase)))
        far<40 && (v += log(-expm1(complex(-far,phase))))
        near += step
        far += step
    end
    xor(thin,xor(real(z)<0,imag(z)<0)) ? conj(v) : v
end
