using Printf
include(joinpath(@__DIR__,"..","src","volumes","integrate.jl"))

function main(args)
    if "--help" in args || "-h" in args
        println("""
        julia --project=. -t auto bin/volumes.jl [N ...] [options]

        Estimate the volumes for genera 1, 2 and 3 on one labelled real
        chamber, for equal errors and targets +1, -1, +1. Default degree 2.
          --grid M       WP grid order, 3 to 14 (default 8)
          --step H       Numerov mesh step (default 0.16)
          --samples N    points per sector and repetition (default 512)
          --repeats R    independent shifts, at least 2 (default 6)
          --seed K       random seed (default 2026)
          --csv FILE     also write the table as CSV
        """)
        return
    end
    degrees = Int[]
    opt = Dict("--grid"=>"8","--step"=>"0.16","--samples"=>"512",
               "--repeats"=>"6","--seed"=>"2026","--csv"=>"")
    k = 1
    while k<=length(args)
        a = args[k]
        if haskey(opt,a)
            k+=1
            k<=length(args) || error("missing value for $a")
            opt[a]=args[k]
        elseif startswith(a,"-")
            error("unknown option $a, see --help")
        else
            push!(degrees,parse(Int,a))
        end
        k+=1
    end
    isempty(degrees) && push!(degrees,2)
    readint(x)=parse(Int,opt["--"*x])
    grid_order, samples, repeats, seed=readint.(("grid","samples","repeats","seed"))
    step = parse(Float64,opt["--step"])
    println(stderr, "grid=$grid_order step=$step points=$(14*samples*repeats) repeats=$repeats seed=$seed")
    r = band_volumes(degrees;grid_order,step,samples,repeats,seed,verbose=true)
    out = IOBuffer()
    println(out,"degree,measure,genus,volume,shift_se,fraction,chamber_volume")
    for (m,name) in enumerate(("WP","hyperbolic"))
        total = (r.wp_volume,r.entropy_volume)[m]
        @printf(stderr,"%s: chamber %.9f, raw check %.8f ± %.3g\n",name,total,r.check[m],r.check_errors[m])
        for (j,n) in enumerate(degrees), g in 1:3
            v = r.volumes[m,g,j]
            @printf(out,"%d,%s,%d,%.9g,%.3g,%.9g,%.10g\n",n,name,g,v,r.errors[m,g,j],v/total,total)
        end
    end
    table = String(take!(out))
    print(table)
    isempty(opt["--csv"]) || write(opt["--csv"],table)
    println(stderr,"shift_se excludes grid, ODE and genus classification errors.")
end

abspath(PROGRAM_FILE)== (@__FILE__) && main(ARGS)
