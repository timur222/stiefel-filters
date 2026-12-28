# Tests for docs/volumes-haar-curves.md and docs/volumes-haar-series.md.
# Run with: julia --project=. test/haar_curves.jl
module TestHaarCurves

using Test

# Enumerate the monodromy cycles over the three cusps, independently of
# the divisor sums. Pairs are taken modulo simultaneous change of sign.
function cusp_data(n)
    function representative(u,v)
        min((u,v),(mod(-u,2n),mod(-v,2n)))
    end
    counts = Int[]
    degree = 0
    for (a,b) in ((0,1),(1,0),(1,1))
        rows = Set(representative(u,v) for u in a:2:2n-1 for v in b:2:2n-1
                   if gcd(u,v,2n)==1)
        degree=length(rows)
        count=0
        while !isempty(rows)
            count+=1
            r=first(rows)
            while r in rows
                delete!(rows,r)
                u,v=r
                r=representative(u,mod(v+2u,2n))
            end
        end
        push!(counts,count)
    end
    degree,Tuple(counts)
end

function formula(n)
    e=trailing_zeros(n)
    m=n>>e
    phi(d)=count(k->gcd(k,d)==1,1:d)
    s=sum(phi(d)*phi(m÷d) for d in 1:m if m%d==0)
    j=m^2
    for p in 2:m
        m%p==0 && phi(p)==p-1 && (j-=j÷p^2)
    end
    c=(1<<e)*s÷2
    (4^e*j÷2,((e+1)*c,c,c))
end

function contacts5(t)
    y=sqrt((1+2t)*(1-2t-4t^2))
    b=-t^2*(1+2t)/(1+t)^2
    T=-t^2
    H=8t^4+12t^3+8t^2+4t+1
    W=(1+2t)^2
    L=(-H-W*y)/(8*(1+t)^4)
    R=(-H+W*y)/(8*(1+t)^4)
    A=(T-R)/(T-L)
    M(u)=A*(u-L)/(u-R)
    [A,A/M(b),M(0),A/M(0),M(b),one(t)]
end

function contacts6(x)
    y=sqrt(x*(x^2-x+1))
    A=16x^3*(x^2-x+1)/((x-1)^6*(x+1)^2)
    X5=4x^2*y/((x^2-1)*(x^2+1+2y))
    [A,A/X5,4x^2/(x-1)^4,4x*y/((x-1)^3*(x+1)),
     4y^2/(x^2-1)^2,X5,one(x)]
end

function agm(b)
    a=one(b)
    for _ in 1:20
        a,b=(a+b)/2,sqrt(a*b)
    end
    a
end

function nodes(n,z,chart)
    if chart==:q
        f=[one(z)+2sum(z^(m*m)*cospi(BigFloat(j*m)/n) for m in 1:48) for j in 0:n]
        return [(f[n+1]*f[n-j+1]/(f[1]*f[j+1]))^2 for j in 0:n]
    end
    g=[sum(z^(n*m^2+j*m) for m in -48:48) for j in 0:n]
    [z^(n-j)*(g[n+1]*g[n-j+1]/(g[1]*g[j+1]))^2 for j in 0:n]
end

# Direct Jacobi products. Keep log Q=n log z before taking fourth roots.
function product_theta(b,j,n,z,chart)
    logQ=(chart==:q ? 1 : n)*log(z)
    iw=chart==:q ? im*BigFloat(pi)*j/(2n) : j*log(z)/2
    Q=exp(logQ)
    v=exp(iw)
    f=b==1 ? im*exp(logQ/4)*(inv(v)-v) :
      b==2 ? exp(logQ/4)*(inv(v)+v) : one(v)
    sign=(b==1 || b==4) ? -1 : 1
    step=Q^2
    t,u=step,(b<=2 ? step : Q)
    c=sign*(v^2+inv(v^2))
    while abs2(t)>big"1e-140"
        f*=(1-t)*(1+u*(c+u))
        t*=step
        u*=step
    end
    f
end

function check_differences(n,chart)
    rho=exp(-BigFloat(pi)/(2sqrt(BigFloat(n))))
    z=rho*cis(BigFloat(7)/11)
    X=nodes(n,z,chart)
    b=chart==:q ? 4 : 2
    sgn=chart==:q ? 1 : -1
    theta(a,k)=product_theta(a,k,n,z,chart)
    T1=[theta(1,k) for k in 1:2n-1]
    T3=[theta(3,k) for k in 0:n]
    factor=sgn*(theta(b,0)/T3[1])^2*theta(6-b,0)^2
    for j in 1:n, i in 0:j-1
        value=factor*T1[j+i]*T1[j-i]/(T3[j+1]*T3[i+1])^2
        @test X[j+1]-X[i+1] ≈ value rtol=big"1e-48"
    end
end

function check_limits(n)
    z=big"1e-12"
    X,Y=nodes(n,z,:p),nodes(n,z,:q)
    function anchors(X,j)
        l,h=X[j+1],X[j+2]
        a=[(l-X[1])/(h-X[1]),l/h,one(l)]
        j<n-1 && push!(a,(1-l)/(1-h))
        a
    end
    s(j)=sinpi(BigFloat(j)/(2n))^2
    for j in 1:n-1
        a,b=anchors(X,j),anchors(Y,j)
        @test 1-a[1]/a[2] ≈ 4z^j rtol=big"1e-9"
        @test a[2] ≈ (j==n-1 ? 4z : z) rtol=big"1e-9"
        @test b[1] ≈ s(j)/s(j+1) rtol=big"1e-9"
        @test 1-b[2] ≈ 16z*(s(j+1)-s(j)) rtol=big"1e-9"
        if j<n-1
            @test 1-inv(a[4]) ≈ 4z^(n-j-1) rtol=big"1e-9"
            @test b[4] ≈ (1-s(j))/(1-s(j+1)) rtol=big"1e-9"
        end
    end
end

# Bound the two product majorants from Section 5. Exercise the logarithmic
# primitive on Li2(1-z)-Li2(1)=-Li2(z)-log(z)log(1-z).
function check_bounds(n)
    sigma=BigFloat(pi)/(2sqrt(BigFloat(n)))
    rho=exp(-sigma)
    R=rho^2
    @test -sum(log1p(-rho^m) for m in 1:200) <= BigFloat(pi)^2/(6sigma)
    @test sum(m*rho^m/(1-rho^m) for m in 1:200) <= BigFloat(pi)^2/(6sigma^2)
    li(k,x)=sum(x^m/m^k for m in 1:200)
    full=log(R)*li(2,R)-2li(3,R)
    F,G=BigFloat(pi)^2/6,-log1p(-rho)
    for N in (1,5,20,50)
        part=sum(R^m/m^2*(log(R)-2/BigFloat(m)) for m in 1:N)
        bound=(R/rho)^(N+1)/(N+1)*(F+(2sigma+inv(BigFloat(N+1)))*G)
        @test abs(part-full) < bound
    end
end

@testset "Contact curves and local parameters" begin
    @testset "Monodromy and genera" begin
        for n in 2:64
            d,c=cusp_data(n)
            @test (d,c)==formula(n)
            g=1+(d-sum(c))//2
            if n<=12
                @test g==(0,0,0,1,1,4,5,7,9,16,13)[n-1]
            else
                @test g>1 && isinteger(g)
            end
        end
    end
    setprecision(BigFloat,640) do
        @testset "Algebraic formulas for degrees 5 and 6" begin
            for k in (1,5,27,73,91,99)
                fraction=BigFloat(k)/100
                for X in (contacts5((sqrt(BigFloat(5))-1)*fraction/4),
                          contacts6((2+sqrt(BigFloat(3)))/fraction))
                    n=length(X)-1
                    A=X[1]
                    @test 0<A<1 && all(>(0),diff(X))
                    q=exp(-BigFloat(pi)*agm(sqrt(A))/agm(sqrt(1-A)))
                    @test all(isapprox.(X,nodes(n,q,:q);rtol=big"1e-90"))
                end
            end
        end
        @testset "Theta products and endpoint coefficients" begin
            for n in (2,3,4,5,6,9,12)
                check_differences(n,:p)
                check_differences(n,:q)
                check_limits(n)
                check_bounds(n)
            end
        end
    end
end
end
