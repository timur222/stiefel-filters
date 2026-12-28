# Independent quadrature of the ordered spectral angles, including a
# residue calculation in degree two. See docs/volumes-haar-quadrature.md.
# Intentionally separate from the fast unit tests. Only Julia Base is used.
module HaarQuadrature
include(joinpath(@__DIR__,"..","bin","haar_constants.jl"))

function gl(n)
    out = Tuple{BigFloat,BigFloat}[]
    tol = 32eps(BigFloat)
    for k=1:cld(n,2)
        x = cos(BigFloat(pi)*(k-0.25)/(n+0.5))
        while true
            p,b=one(x),zero(x)
            for i=1:n
                p,b=((2i-1)*x*p-(i-1)*b)/i,p
            end
            dp = n*(x*p-b)/(x*x-1)
            y = x-p/dp
            if abs(y-x) <= tol
                w=inv((1-x*x)*dp^2)
                push!(out,((1-x)/2,w))
                2k==n+1 || push!(out,((1+x)/2,w))
                break
            end
            x=y
        end
    end
    sort!(out)
end

# moments T_j on 0 to x and x to q.
function T(x,s,c,r,t)
    # s=sin q, c=cos q, r=sin(q-x), t=cos(q-x)
    z = x
    ss,rr=s*s,r*r
    a,b=s*c,r*t
    for j in 2:2:10
        z = ((j-1)*z - a+b)/j
        a *= ss
        b *= rr
    end
    out = Vector{BigFloat}(undef,9)
    out[1]=z
    v = zero(s)
    cterm = r^10
    p = s*t-c*r
    y = iszero(r) ? zero(s) : p/r
    for k=0:7
        z,v=(k*v+(2k-10)*c*z -s*(cterm - (k==0 ? s^10 : 0)))/(10-k),z
        cterm *= y
        out[k+2]=z
    end
    out
end

function Delta(t,h,p)
    pol = NTuple{3,BigFloat}[]
    for k in 0:2
        push!(pol,(h^2*t[k+7]+2t[k+5]+p^2*t[k+3],2(h*t[k+6]+p*t[k+4]),t[k+5]))
    end
    a,b,c=pol
    BigFloat[a[1]*c[1]-b[1]^2,a[2]*c[1]+a[1]*c[2]-2b[1]*b[2],
        a[1]*c[3]+a[2]*c[2]+a[3]*c[1]-b[2]^2-2b[1]*b[3],
        a[2]*c[3]+a[3]*c[2]-2b[2]*b[3],a[3]*c[3]-b[3]^2]
end
# I=2Re coeff [t^5] F(z+t)*poly(z+t)/(z+t-conj(z))^6.
function integral(q,p)
    s,c=sincos(q)
    h=inv(p)
    x=atan(s/(h+c))
    t=inv(sqrt((h+c)^2+s*s))
    L=T(x,s,c,h*s*t,(h*c+1)*t)
    R=T(q,s,c,zero(q),one(q))-L
    poly=Delta(L,h,p)+Delta(R,h,p)
    z = complex((h+p)*c,(h-p)*s)
    b = complex((h-p)*c,(h+p)*s)
    d = b*b
    F0 = b*complex(log(p),BigFloat(pi)-q)
    F = [F0]
    prev = zero(z)
    for k in 0:4
        adj = k==0 ? d : k==1 ? 2z : k==2 ? one(z) : zero(z)
        push!(F,((1-2k)*z*F[end]+(2-k)*prev-adj)/((k+1)*d))
        prev = F[end-1]
    end
    # coefficient of polynomial around z via Taylor shift.
    P = Complex{BigFloat}.(poly)
    for j in 4:-1:1, k in j:4
        P[k] += z*P[k+1]
    end
    denom = complex(zero(p),2imag(z))
    acc = zero(z)
    coef = inv(denom^6)
    for k=5:-1:0
        y = zero(z)
        for j in 0:min(4,k)
            y += P[j+1]*F[k-j+1]
        end
        acc += coef*y
        coef = -(11-k)*coef/((6-k)*denom)
    end
    2real(acc)*s^12
end
function degree_two(n; m=8)
    G=gl(n)
    H=G
    πb = BigFloat(pi)
    norm = 2^31/(3*πb^5)
    cuts = zeros(BigFloat,5)
    u0=BigFloat(3)/5
    p0=(1-u0)/(1+u0)
    for i in 1:5
        v=zero(πb)
        for (x,wx) in G,(y,wy) in H
            if i==5
                q=πb*y
                p=p0*x^m
                jac=πb*m/x
            else
                u = i<=2 ? u0*x : u0*x*y
                q = i<=2 ? πb*x*y/2 : πb*x/2
                if iseven(i)
                    q = πb-q
                end
                p=(1-u)/(1+u)
                jac=πb*u0*x/(1-u*u)
            end
            v+=wx*wy*jac*integral(q,p)
        end
        cuts[i] = v*norm
    end
    cuts
end
function cellmoments(x,s,c,k)
    t = inv(sqrt(1+k*(2c+k)))
    T(x,s,c,k*s*t,(1+k*c)*t)
end
function tri(U,V,D)
    function f(k)
        y = zero(D[1])
        for j in 1:5
            y += D[j]*(U[8+k-j] - V[8+k-j])
        end
        y
    end
    f(0)*f(2)-f(1)^2
end
function contact_parameter(A)
    f=Float64(A)
    x=cbrt(f)
    for k=1:6
        x=(x^3*(3x+4)+f)/(2*(x^2*(2x+3)-f))
    end
    u=BigFloat(x)
    for k=1:3
        a=u*u
        u=(a*u*(3u+4)+A)/(2*(a*(2u+3)-A))
    end
    u
end
function angle3(q,s,c,x,y,u,v,Tfull,N)
    a=x*y; b=u*v
    A=u*y;B=a+b;C=x*v
    rho=contact_parameter(a/b)
    k1=(u/x)*rho*(2+rho)
    k2=(y/v)/(rho*(2+rho))
    T1=cellmoments(atan(s,k1+c),s,c,k1)
    T2=cellmoments(atan(s,k2+c),s,c,k2)
    D=(A*A,2A*B,2A*C+B*B,2B*C,C*C)
    (a*b)^2*(tri(T1,N,D)+tri(T2,T1,D)+tri(Tfull,T2,D))
end
function acute_sector(n;nz=n)
    power=3
    G=gl(n)
    H=nz==n ? G : gl(nz)
    zeta=[(z^power/2,w*power*z^(power-1)) for (z,w) in H]
    N=zeros(BigFloat,9)
    πb=BigFloat(pi)
    total=zero(πb)
    for (x,wx) in G
        q=πb*x/2
        s,c=sincos(q)
        Tfull=T(q,s,c,zero(q),one(q))
        t=πb-q
        subtotal=zero(πb)
        for (y,wy) in G
            p=t*y^3
            sp,cp=sincos(p)
            se=s*cp+c*sp
            spq=c*cp-s*sp
            v=zero(πb)
            for (z,wz) in zeta
                a=p*z
                sa,ca=sincos(a)
                sr=sp*ca-cp*sa
                sqr=se*ca-spq*sa
                sqa=s*ca+c*sa
                v+=wz*angle3(q,s,c,sa,sr,sqa,sqr,Tfull,N)
            end
            subtotal+=wy*3y^2*p*se^2*v
        end
        total+=wx*t*subtotal/s^8
    end
    2^29*total/(6*πb^4)
end
function ang(q)
    s,c=sincos(q)
    Tfull=T(q,s,c,zero(q),one(q))
    s,c,Tfull
end
function params(ρ,v,jac)
    α=(1+2ρ)/ρ^2
    β=inv(ρ*(ρ+2))
    t2=α*β
    weight=t2^3*(t2-1)^2*3*(1+ρ)^2/(ρ*(1+2ρ)*(2+ρ))*jac
    k1=α*v/β
    k2=v
    A=α*v
    C=β/v
    B=1+t2
    D=(A*A,2A*B,2A*C+B*B,2B*C,C*C)
    (A,C,k1,k2,D,weight)
end
function integrand(angle,Z,N,known=nothing)
    s,c,Tfull=angle
    A,C,k1,k2,D,weight=Z
    T1=cellmoments(atan(s,k1+c),s,c,k1)
    T2=known===nothing ? cellmoments(atan(s,k2+c),s,c,k2) : known
    d=(1+A*(A-2c))*(1+C*(C-2c))
    weight*(s*s/d)^6*(tri(T1,N,D)+tri(T2,T1,D)+tri(Tfull,T2,D))
end
function sector(i,n;Nx=n,Ny=n,Nz=n)
    if i==0
        return acute_sector(n;nz=Nz)
    end
    X=gl(Nx)
    Y=Ny==Nx ? X : gl(Ny)
    G=Nz==Nx ? X : gl(Nz)
    N=zeros(BigFloat,9)
    πb=BigFloat(pi)
    total=zero(πb)
    if i<=4
        angles=[(ang(πb*(1-z/2)),wz) for (z,wz) in G]
        for (x,wx) in X,(y,wy) in Y
            r,t= isodd(i) ? (x,x*y) : (x*y,x)
            if i<=2
                ρ=r*r
                v0=r/sqrt((ρ+2)*(1+2ρ))
                v=v0+(.5-v0)*t
                jac=2r*x*(.5-v0)/v
            else
                ρ=r
                v=2/t
                jac=x/t
            end
            par=params(ρ,v,jac)
            v1=zero(πb)
            for (θ,wz) in angles
                v1+=wz*integrand(θ,par,N)
            end
            total+=wx*wy*v1
        end
    else
        for (x,wx) in X,(y,wy) in Y
            u,t= isodd(i) ? (x,x*y) : (x*y,x)
            angle=ang(πb*(1-u/2))
            v=i<=6 ? 1-t/2 : inv(1-t/2)
            jac=x/(2-t)
            v1=zero(πb)
            s,c,_=angle
            T2=cellmoments(atan(s,v+c),s,c,v)
            for (z,wz) in G
                par=params(z,v,jac)
                v1+=wz*integrand(angle,par,N,T2)
            end
            total+=wx*wy*v1
        end
    end
    2^31*total/(6*πb^4)
end

# In degree three, i=0 is the acute sector, and each of the four
# remaining ranges is split into two triangles.
function degree_three(full)
    orders = full ? [(80,80,80),(54,54,45),(52,52,45),(36,36,36),(60,68,46),
                     (52,52,52),(44,44,44),(60,60,60),(60,60,60)] : fill((18,18,18),9)
    parts=zeros(BigFloat,9)
    Threads.@threads :dynamic for i in 0:8
        nx,ny,nz=orders[i+1]
        parts[i+1]=sector(i,nx;Ny=ny,Nz=nz)
    end
    sum(parts)
end

function check(n,full)
    n in (2,3) || error("expected degree 2 or 3")
    bits = n==2 ? (full ? 660 : 240) : (full ? 224 : 150)
    setprecision(BigFloat,bits) do
        y = n==2 ? sum(degree_two(full ? 205 : 24)) : degree_three(full)
        ref = HaarConstants.probability(n;digits=full ? 180 : 50)
        println("n = ",n,", quadrature = ",y)
        println("absolute difference = ",abs(y-ref))
        tolerance = full ? (n==2 ? big"1e-143" : big"1e-27") : big"1e-5"
        @assert abs(y-ref) < tolerance
    end
end

function main(args)
    ns=[parse(Int,s) for s in args if s!="--full"]
    for n in (isempty(ns) ? [2,3] : ns)
        check(n,"--full" in args)
    end
end
abspath(PROGRAM_FILE)==(@__FILE__) && main(ARGS)
end
