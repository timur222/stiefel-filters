"""Closed forms for the genus-one probabilities of degrees 2 and 3."""
module HaarConstants
using Printf
const TABLE = joinpath(@__DIR__,"..","data","three_bands","haar-constants.tsv")

function exact_number(t)
    v = split(t,'/')
    length(v)==1 && return parse(BigFloat,v[1])
    length(v)==2 || throw(ArgumentError("invalid coefficient $t"))
    parse(BigFloat,v[1])/parse(BigFloat,v[2])
end

# Only 1/4, 1/3, 1/2, 2/3 and 3/4 occur. The geometric tail after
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
    Dict("1"=>one(BigFloat),"p"=>p,"l"=>l,"m"=>log(BigFloat(3)),"Z"=>zeta3)
end

function term(t,constants)
    get!(constants,String(t)) do
        parts = match(r"^Li([234])\(([0-9]+/[0-9]+)\)$", t)
        isnothing(parts) && throw(ArgumentError("unknown constant $t"))
        polylogarithm(parse(Int,parts[1]),exact_number(parts[2]))
    end
end

"""P₁(n), evaluated with guard digits for the cancellations in the formula."""
function probability(n::Int;digits=60)
    n in (2,3) || throw(ArgumentError("closed forms are available for n=2 and n=3"))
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
        println("julia --project=. bin/haar_constants.jl [2] [3] [--digits N]")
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
    isempty(ns) && append!(ns,(2,3))
    for n in ns
        y=probability(n;digits)
        setprecision(BigFloat,precision(y)) do
            @printf("P1(%d) = %.*f\n",n,digits,y)
            if n==2
                @printf("P2(2) = %.*f\n",digits,1-y)
                println("P3(2) = 0")
            else
                @printf("P2(3) + P3(3) = %.*f\n",digits,1-y)
            end
        end
    end
end
abspath(PROGRAM_FILE)==(@__FILE__) && main(ARGS)
end
