# Numerical diagnostics for docs/volume-constants.md, standard libraries only.
module VolumeConstants
using Printf
include("hyperbolic_two.jl")
include(joinpath(@__DIR__, "..", "src", "volumes", "entropy.jl"))

# Elliptic integral with modulus sin(pi/12) via the arithmetic-geometric mean.
function elliptic_constant()
    a,b = 1.,cospi(1/12)
    for _ in 1:6
        a,b = (a+b)/2,sqrt(a*b)
    end
    K = pi/(2a)
    pi/(cbrt(4)*K^2)
end

# Independent 3-D integral over half of genus 2 and its reflection.
# The three log-ratios of consecutive marks are c+a, a+b, c.
function integrand(a,b,c)
    x,y,z = c+a,a+b,c
    l = map(k->log(-expm1(-k)),(x,y,z))
    gaps = (-x-y-z,-y-z+l[1],-z+l[2],l[3])
    entropy_density(gaps)/exp(sum(l))
end
# Use all six possible orderings of the three compactified variables.
# The resulting products absorb singularities where several vanish.
function direct_volume(n)
    rule = [((1+t)*.5,w) for (t,w) in HyperbolicTwo.gauss(n)]
    pieces = zeros(n)
    f(q)=3(q/(1-q))^3
    df(q)=9q^2/(1-q)^4
    Threads.@threads for j in 1:n
        r,wr=rule[j]
        s = 0.
        for (u,wu) in rule, (v,wv) in rule
            x,y,z=r,u*r,v*u*r
            a,b,c=f(x),f(y),f(z)
            d = integrand(a,b,c)+integrand(a,c,b)+integrand(b,a,c)+integrand(b,c,a)+integrand(c,a,b)+integrand(c,b,a)
            s += d*2wu*wv*x*y*df(x)*df(y)*df(z)
        end
        pieces[j]=s*wr
    end
    sum(pieces)
end

# On the section B=exp(-t), C=1+B, put v=((1-r)/r)^3.
# Full section: u=s^3/(s^3+(1-s)^3). Exception: u=B*s^3/(C+v).
# Work with log(u) so that u can be much smaller than floatmin.
function section(t,n=30)
    p = [(0.5*(1+x),w) for (x,w) in HyperbolicTwo.gauss(n)]
    full = bad = 0.
    for (r,wr) in p, (s,ws) in p
        v = ((1-r)/r)^3
        u = s^3/(s^3+(1-s)^3)
        f = entropy_density((-t+log(u),-t+log1p(-u),0.,log(v)))
        lu = -t+3log(s)-log1p(exp(-t)+v)
        g = entropy_density((-t+lu,-t+log1p(-exp(lu)),0.,log(v)))
        factor = t^2*wr*ws*9/(r*(1-r)*s)
        full += factor*f/(1-s)
        bad += factor*2g*exp(t/3)/(1-exp(lu))
    end
    (;t,full,ratio=bad/full,second=t*(sqrt(pi/(2sqrt(3)*full))-1))
end

# Integrate the power series for -log(2 sin(t/2)). Here 0<t<=pi.
function clausen(t)
    zeta(k) = k==1 ? pi^2/6 : k==2 ? pi^4/90 : k==3 ? pi^6/945 :
        sum(Float64(j)^(-2k) for j=1:512)
    t*(1-log(t)+sum((t/(2pi))^(2k)*zeta(k)/(k*(2k+1)) for k=1:26))
end

function candidates()
    G = ENTROPY_VOLUME
    a,b,c = log(2),log(3),log(1+sqrt(2))
    z = 1.2020569031595943  # zeta(3)
    values = Pair{String,Float64}[
        "G"=>G, "pi²"=>pi^2, "ln²2"=>a*a, "ln²3"=>b*b, "ln2 ln3"=>a*b,
        "pi ln2"=>pi*a, "pi ln3"=>pi*b, "pi ln(1+√2)"=>pi*c,
        "pi ln(phi)"=>pi*log((1+sqrt(5))/2), "pi"=>pi, "ln2"=>a, "ln3"=>b,
        "1"=>1., "zeta(3)"=>z, "zeta(3)/pi"=>z/pi, "e"=>exp(1.),
        "√3"=>sqrt(3), "√2"=>sqrt(2), "G/√3"=>G/sqrt(3), "G/√2"=>G/sqrt(2),
        "ln²(1+√2)"=>c^2, "c_hyp"=>elliptic_constant()]
    for k in 3:12, j in 1:k-1
        gcd(j,k)==1 && push!(values,"Cl₂($j pi/$k)"=>clausen(j*pi/k))
    end
    values
end

function search(v;bound=48)
    terms = candidates()
    nearest = (Inf,0,0,0,0,0)
    for i in eachindex(terms), j in 1:i-1, d in 1:bound, a in -bound:bound
        x,y = last(terms[i]),last(terms[j])
        b = clamp(round(Int,(d*v-a*x)/y),-bound,bound)
        err = abs(v-(a*x+b*y)/d)
        if err < nearest[1]
            nearest = (err,a,i,b,j,d)
        end
    end
    err,a,i,b,j,d = nearest
    (;count=length(terms),bound,err,a,X=first(terms[i]),b,Y=first(terms[j]),d)
end

function main()
    v = HyperbolicTwo.hyperbolic_two()
    @printf("V1 = %.13f   V2 = %.13f   V2/G = %.13f\n",ENTROPY_VOLUME-v,v,v/ENTROPY_VOLUME)
    println("Nearest combination ", search(v))
    println("Direct 3-D quadrature")
    for n in (16,24,32,40)
        println((;n,V2=direct_volume(n)))
    end
    println("Sections at fixed t, limits for full, ratio, second ",
        (pi/(2sqrt(3)),elliptic_constant(),5pi/(6sqrt(3))+1.5log(3)))
    for t in (40.,100.,300.,1000.,2000.)
        println(section(t))
    end
end
abspath(PROGRAM_FILE)==(@__FILE__) && main()
end
