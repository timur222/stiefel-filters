"""Closed forms for the genus-one probabilities of degrees 2, 3 and 4."""
module HaarConstants
using Printf
const TABLE = joinpath(@__DIR__,"..","data","three_bands","haar-constants.tsv")

function exact_number(t)
    v = split(t,'/')
    length(v)==1 && return parse(BigFloat,v[1])
    length(v)==2 || throw(ArgumentError("invalid coefficient $t"))
    parse(BigFloat,v[1])/parse(BigFloat,v[2])
end

# All arguments are positive and at most 3/4. The geometric tail after
# 3*(precision+8) terms is less than 2^(-precision) on this whole interval.
function polylogarithm(k,x)
    k in 2:4 && 0<x<=0.75 || throw(ArgumentError("invalid series argument"))
    s = zero(BigFloat)
    for j in (3*(precision(BigFloat)+8)):-1:1
        s = x*(s+inv(BigFloat(j)^k))
    end
    s
end

function constant_table()
    l = log(BigFloat(2))
    p = BigFloat(pi)^2
    # Li₃(1/2) = 7ζ(3)/8 - π² log(2)/12 + log(2)^3/6.
    zeta3 = 8*(polylogarithm(3,BigFloat(0.5))+p*l/12-l^3/6)/7
    r = sqrt(BigFloat(2))
    Dict("1"=>one(BigFloat),"p"=>p,"pi"=>BigFloat(pi),"l"=>l,
         "m"=>log(BigFloat(3)),"Z"=>zeta3,"r"=>r,"h"=>log(1+r),
         "G"=>BigFloat(Base.MathConstants.catalan),"a"=>r-1,"b"=>r/2,
         "c"=>1-r/2,"d"=>(r-1)^2,"f"=>2-r)
end

function term(t,constants)
    get!(constants,String(t)) do
        parts = match(r"^Li([234])\(([0-9]+/[0-9]+|[abcdf])\)$", t)
        isnothing(parts) && throw(ArgumentError("unknown constant $t"))
        x = haskey(constants,parts[2]) ? constants[parts[2]] : exact_number(parts[2])
        polylogarithm(parse(Int,parts[1]),x)
    end
end

"""P₁(n), evaluated with guard digits for the cancellations in the formula."""
function probability(n::Int;digits=60)
    n in (2,3,4) || throw(ArgumentError("closed forms are available for n=2, n=3 and n=4"))
    digits>=1 || throw(ArgumentError("digits must be positive"))
    setprecision(BigFloat,ceil(Int,(digits+40)*log2(10))) do
        constants=constant_table()
        s=zero(BigFloat)
        for row in Iterators.drop(eachline(TABLE),1)
            degree,_,coefficient,monomial=split(row,'\t')
            parse(Int,degree)==n || continue
            s+=exact_number(coefficient)*prod(term(t,constants) for t in split(monomial,'*'))
        end
        answer=s/constants["p"]^2
        0<answer<1 || error("invalid probability")
        answer
    end
end

function main(args)
    if "-h" in args || "--help" in args
        println("julia --project=. bin/haar_constants.jl [2] [3] [4] [--digits N]")
        println("Closed forms for P1. Use bin/haar_proof.py for interval bounds and exact verification.")
        return
    end
    ns=Int[]
    digits=60
    k=1
    while k<=length(args)
        if args[k]=="--digits"
            k+=1
            k<=length(args) || error("expected --digits N")
            digits=parse(Int,args[k])
        else
            push!(ns,parse(Int,args[k]))
        end
        k+=1
    end
    isempty(ns) && append!(ns,(2,3,4))
    for n in ns
        y=probability(n;digits)
        setprecision(BigFloat,precision(y)) do
            @printf("P1(%d) = %.*f\n",n,digits,y)
            if n==2
                @printf("P2(2) = %.*f\n",digits,1-y)
                println("P3(2) = 0")
            else
                @printf("P2(%d) + P3(%d) = %.*f\n",n,n,digits,1-y)
            end
        end
    end
end
abspath(PROGRAM_FILE)==(@__FILE__) && main(ARGS)
end
