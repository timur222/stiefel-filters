# Second term of the full hyperbolic genus-one volume at large degree.
# Julia 1.11, standard libraries only.
module GenusOneCoefficient
using LinearAlgebra

function rule(n)
    q = eigen(SymTridiagonal(zeros(n),[k/sqrt(4k^2-1) for k=1:n-1]))
    [(0.5*(1+t),q.vectors[1,j]^2) for (j,t) in enumerate(q.values)]
end

# K has parameter y = 1/(1+exp(-s)). Form sqrt(1-y) directly.
function logK(s)
    a = 1.
    b = exp(-0.5*max(s,0.))/sqrt(1+exp(-abs(s)))
    for _=1:14
        a,b = (a+b)/2,sqrt(a*b)
    end
    log(pi/(2a))
end

function beta_logK(n)
    p = rule(n)
    B = L = 0.
    for j in 0:131, (x,w) in p
        r = j+x
        wt = w*exp(-r/3)/(1+exp(-r))^(2/3)
        L += wt*(logK(r)+logK(-r))
        B += 2wt
    end
    B,L/B
end

# Euler-Maclaurin tail, evaluated without subtracting nearly equal numbers.
function zeta_m1(p,M=32)
    v = sum(k^(-p) for k=2.:M-1)
    w = M^(1-p)/(p-1)+.5*M^(-p)
    a = p*M^(-p-1)
    for (j,b) in enumerate((1/6,-1/30,1/42,-1/30,5/66,-691/2730,7/6))
        w += b*a/factorial(2j)
        a *= (p+2j-1)*(p+2j)/M^2
    end
    v+w
end

function mean_S(B,N)
    a,b = 1.,0.
    s = total = 0.
    for j in 1:N
        s += a/(j-2/3)
        total += s*zeta_m1(j+1/3)/(j+1/3)
        a,b = ((3(j-1)/2+2/3)*a-(j-1)/2*b)/j,a
    end
    cbrt(2)/B*total
end

# Independent quadrature of S(u) using r=1-sqrt(u), u=(1-r)^2.
# For r<1/M approximate S by the continuous envelope at m+1=1/r.
# Taylor's theorem for log(m+1)+m*log(1-r) gives an O(r^2) error,
# hence an integrated error O(M^(-7/3)).
function direct_S(B,M)
    p = rule(12)
    total = 0.
    for j in 2:M-1, (x,w) in p
        step = 1/(j*(j+1))
        r = 1/(j+1)+x*step
        S = log(j)+(j-1)*log1p(-r)
        total += w*step*S /(r^(2/3)*cbrt(1-r)*(1-r/2)^(2/3))
    end
    # On the remaining part r > 1/2, j=1 gives S=0.
    # Integrate the r<1/M tail with r=exp(-s)/M.
    for k=0:131, (x,w) in p
        s = k+x
        r = exp(-s)/M
        T = log(M)+s+(1/r-1)*log1p(-r)
        total += w*T*cbrt(r/(1-r))/(1-r/2)^(2/3)
    end
    cbrt(2)/B*total
end

function coefficient(order=8,N=64)
    B,avg_logK = beta_logK(order)
    avg_S = mean_S(B,N)
    c = avg_logK+avg_S-5pi/(12sqrt(3))-.75log(3)
    (;order,N,avg_logK,avg_S,c,second=pi/(2sqrt(3))*c)
end

if abspath(PROGRAM_FILE)==(@__FILE__)
    for n in (3,5,8,11)
        println(coefficient(n,8n))
    end
    B,_ = beta_logK(10)
    for M in (128,1024,8192,65536)
        println((;M,direct_S=direct_S(B,M)))
    end
end
end
