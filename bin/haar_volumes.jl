# Genus probabilities on the labelled chamber of M₀,₆(ℝ) for Haar SU(6).
module HaarVolumes
using LinearAlgebra, Printf
include(joinpath(@__DIR__,"..","src","volumes","haar_one.jl"))
include(joinpath(@__DIR__,"..","src","volumes","haar_two.jl"))
include(joinpath(@__DIR__,"..","src","volumes","haar_mc.jl"))

function probabilities(n; first_order=32, order=16, orbit_order=44, cutoff=16.)
    n>=1 || throw(ArgumentError("expected positive degrees"))
    n==1 && return (1.,0.,0.)
    p1 = HaarOne.probability(n;order=first_order)
    p2 = n==2 ? 1-p1 : HaarTwo.probability(n;order,orbit_order,cutoff)
    p3 = 1-p1-p2
    min(p1,p2,p3)>=0 || error("invalid result for n=$n, increase quadrature orders")
    (p1,p2,p3)
end

function main(args)
    if "-h" in args || "--help" in args
        println("""
        julia --project=. -t auto bin/haar_volumes.jl [N ...] [options]

        Genus probabilities for Haar SU(6), uniformly marked, equal weights.
        Degrees default to 2 and 3. Quadrature orders are not error bounds.
          --first-order K    order for genus 1 (default 32)
          --order K          order for genus 2 (default 16)
          --orbit-order K    order for the two group variables (default 44)
          --cutoff T         restrict −log A to (0,T) for genus 2 (default 16)
          --genus-one        compute only P1, useful at high degrees
          --asymptotics      also print C1, D1 and C2 to stderr
          --mc M             instead sample M independent Haar SU(6) matrices
          --seed K           Monte Carlo seed (default 2026)
          --csv FILE         save the same table as CSV
        """)
        return
    end
    degrees = Int[]
    opt = Dict("--order"=>"16","--orbit-order"=>"44","--first-order"=>"32",
               "--cutoff"=>"16","--seed"=>"2026","--mc"=>"","--csv"=>"")
    first_only = asym = false
    i = 1
    while i <= length(args)
        a = args[i]
        if a=="--genus-one"
            first_only = true
        elseif a=="--asymptotics"
            asym = true
        elseif haskey(opt,a)
            i+=1
            i<=length(args) || error("missing value for $a")
            opt[a]=args[i]
        elseif startswith(a,"-")
            error("unknown option $a, see --help")
        else
            push!(degrees,parse(Int,a))
        end
        i+=1
    end
    isempty(degrees) && append!(degrees,(2,3))
    all(>(0),degrees) || error("expected positive degrees")
    first_order,order,orbit_order = (parse(Int,opt[k]) for k in ("--first-order","--order","--orbit-order"))
    cutoff = parse(Float64,opt["--cutoff"])
    min(first_order,order,orbit_order)>=2 && 0<cutoff<=32 || error("expected orders ≥ 2 and 0 < cutoff ≤ 32")
    out = IOBuffer()
    println(out,first_only ? "degree,P1" : "degree,P1,P2,P3")
    if !isempty(opt["--mc"])
        (first_only || asym) && error("use --mc separately from --genus-one and --asymptotics")
        samples, seed = parse.(Int,(opt["--mc"],opt["--seed"]))
        println(stderr,"Haar SU(6), samples=$samples, seed=$seed")
        values = HaarMC.check(degrees; samples,seed)
        for (j,n) in enumerate(degrees)
            println(out,join((n,values[:,j]...),','))
        end
    else
        for n in degrees
            if first_only
                p1 = n==1 ? 1. : HaarOne.probability(n;order=first_order)
                println(out,n,",",p1)
            else
                vals = probabilities(n;first_order,order,orbit_order,cutoff)
                println(out,join((n,vals...),','))
            end
        end
    end
    table = String(take!(out))
    print(table)
    isempty(opt["--csv"]) || write(opt["--csv"],table)
    if asym
        c1 = HaarOne.coefficient(order=first_order)
        d1 = HaarOne.coefficient2(order=first_order)
        @printf(stderr,"P1 = %.12g/n^3 - %.12g/n^5 + O(n^-7)\n",c1,d1)
        if !first_only
            c2 = HaarTwo.coefficient(;order,inner_order=orbit_order)
            @printf(stderr,"P2 ~ %.7g/n\n",c2)
        end
    end
end

if abspath(PROGRAM_FILE)==(@__FILE__)
    BLAS.set_num_threads(1)
    main(ARGS)
end
end
