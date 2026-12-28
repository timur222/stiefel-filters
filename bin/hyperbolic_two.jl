# Independent high-accuracy check of the n=2 hyperbolic partition.
# Julia 1.11, only standard libraries. Optional arguments: order and cutoff.
module HyperbolicTwo

using LinearAlgebra
using Printf

const CATALAN = 0.91596559417721901505

include(joinpath(@__DIR__, "..", "src", "volumes", "klein.jl"))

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
    klein_distances(x12,x13,x14,x15,x23,x24,x25,x34,x35,x45)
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
