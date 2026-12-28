# Independent high-accuracy check of the n=2 hyperbolic partition.
# Julia 1.11, only standard libraries. Optional arguments: order and cutoff.
module HyperbolicTwo

using LinearAlgebra
using Printf

const CATALAN = 0.91596559417721901505

# Gauss-Legendre on [-1,1] with weights normalized to sum to one.
function gauss(n)
    q = eigen(SymTridiagonal(zeros(n),[k/sqrt(4k^2-1) for k=1:n-1]))
    [(q.values[i],q.vectors[1,i]^2) for i in 1:n]
end
const INNER_RULE = gauss(17)

# Each triple stores a scalar and the partial derivatives in y and z.
# The length is exp(pref/3) times the integral over the real line of
# exp(2v/3) / cbrt(prod(exp(v)+exp(r[k]))). Differentiate the integrand
# before translating v and scaling its height for numerical stability.
# Return the log length and its two derivatives.
function log_length(pref,r)
    rs = first.(r)
    rm = (minimum(rs)+maximum(rs))/2
    rr = rs .- rm
    t = sort(collect(rr))
    lo,hi = t[1]-55,t[4]+55
    n = ceil(Int,(hi-lo)/5)
    width = (hi-lo)/n
    f = fy = fz = 0.
    for j in 1:n
        mid = lo+(j-.5)*width
        for (node,w) in INNER_RULE
            v = mid+node*width/2
            e = exp.(-1 .* abs.(rr .- v))
            s = max(t[1]-v,0.)+max(t[2]-v,0.)+max(v-t[3],0.)+max(v-t[4],0.)
            g = w*exp(-s/3)/cbrt(prod(1 .+ e))
            sy = sz = 0.
            for k in 1:4
                sigma = (v<=rr[k] ? 1. : e[k])/(1+e[k])
                sy += sigma*r[k][2]
                sz += sigma*r[k][3]
            end
            f += g
            fy += sy*g
            fz += sz*g
        end
    end
    (log(f*width)+(pref[1]-2rm-t[3]-t[4])/3, (pref[2]-fy/f)/3,(pref[3]-fz/f)/3)
end

# On the boundary B²=AD, let x=y+z and choose the marked points
# 0, A=exp(-2x), B=exp(-x), C=exp(-z), D=1, infinity. Both y,z>0.
# xij is the log of the ij distance, with its derivatives.
function klein(y,z)
    x = y+z
    f(t) = log(-expm1(-t))
    df(t) = inv(expm1(t))
    x12 = (-2x,-2.,-2.)
    x13 = (-x,-1.,-1.)
    x14 = (-z,0.,-1.)
    x15 = (0.,0.,0.)
    x23 = (-x+f(x),-1+df(x),-1+df(x))
    x24 = (-z+f(x+y),2df(x+y),-1+df(x+y))
    x25 = (f(2x),2df(2x),2df(2x))
    x34 = (-z+f(y),df(y),-1.)
    x35 = (f(x),df(x),df(x))
    x45 = (f(z),0.,df(z))
    l2 = log_length(x23.-x12.-x24.-x25, (x15,x13.-x12,x34.-x24,x35.-x25))
    l3 = log_length(x34.-x13.-x23.-x35, (x15,x14.-x13,x24.-x23,x45.-x35))
    l4 = log_length(x45.-x14.-x24.-x34, (x15,x15.-x14,x25.-x24,x35.-x34))
    l6 = log_length(x15.-x12.-x13.-x14, (x15,x15.-x12,x15.-x13,x15.-x14))
    c = log(1+exp(l2[1]-l3[1])+exp(l4[1]-l3[1]))+l3[1]
    u,v,w = exp(l2[1]-c),exp(l4[1]-c),exp(l6[1]-c)
    d = u.*l2 .+ v.*l4 .+ (1-u-v).*l3
    return (u,v,w), (u*(l2[2]-d[2]),u*(l2[3]-d[3])),
           (v*(l4[2]-d[2]),v*(l4[3]-d[3])), (w*(l6[2]-d[2]),w*(l6[3]-d[3]))
end

# Divergence of F=(u,v,0)/(2(1-w²)(1-u²-v²-w²)) gives hyperbolic volume.
# The other surface C²=AD contributes the same amount, canceling the 2.
function flux(y,z)
    (u,v,w),(uy,uz),(vy,vz),(wy,wz) = klein(y,z)
    ((v*uy-u*vy)*wz+(u*vz-v*uz)*wy)/((1-w*w)*(1-u*u-v*v-w*w))
end

# Numerical closure for x>X. The surface approaches the plane u+w=1.
# Join (u,v,1-u) at x=X to (0,0,1) by (tu,tv,1-tu), integrate in t
# exactly, and check convergence by increasing X. No certified bound.
function tail(y,z)
    (u,v,_),(uy,uz),(vy,vz),_ = klein(y,z)
    (u*(vz-vy)-v*(uz-uy))*log1p((u*u+v*v)/(2u-2u*u-v*v))/(2*(u*u+v*v))
end

function hyperbolic_two(N=48;X=112.)
    N >= 2 && X>0 || throw(ArgumentError("expected order ≥2 and cutoff >0"))
    # Cubic changes in x and min(y,z)/x resolve order-three branching.
    rule = [(((1+t)/2)^3,3((1+t)/2)^2*w) for (t,w) in gauss(N)]
    sums = zeros(N)
    Threads.@threads for j in 1:N
        r,weight = rule[j]
        u = 0.5r
        v = 1-u
        s = 0.
        for (t,w) in rule
            x = t*X
            s += w*x*(flux(x*u,x*v)+flux(x*v,x*u))
        end
        sums[j] = 0.5*X*weight*(s+tail(X*u,X*v)+tail(X*v,X*u))
    end
    sum(sums)
end

function main(args)
    length(args) <= 2 || error("expected optional order and cutoff")
    cases = isempty(args) ? [(24,96.),(32,96.),(40,96.),(48,112.),(56,120.),(64,130.)] :
        [(parse(Int,args[1]),length(args)==2 ? parse(Float64,args[2]) : 112.)]
    println("order,cutoff,genus1,genus2,fraction2")
    for (n,x) in cases
        v = hyperbolic_two(n;X=x)
        @printf("%d,%g,%.15f,%.15f,%.15f\n",n,x,CATALAN-v,v,v/CATALAN)
        flush(stdout)
    end
end

abspath(PROGRAM_FILE)==(@__FILE__) && main(ARGS)

end
