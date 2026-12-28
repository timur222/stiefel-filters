using Printf
include(joinpath(@__DIR__, "..", "src", "volumes", "genus_one.jl"))
const G1 = GenusOne

function main(args)
    if isempty(args) || "--help" in args || "-h" in args
        println("""
        julia --project=. bin/genus_one.jl nodes N (--tau T | --bounds A D)
        julia --project=. -t auto bin/genus_one.jl volume N... [--order M] [--cutoff X]
        julia --project=. -t auto bin/genus_one.jl wp N... [--order M] [--grid K] [--step H]

        nodes   Contacts on [A,D]. With --tau the width is 2 and D=1.
                A hole (B,C) must fit between two consecutive contacts.
        volume  Hyperbolic genus-one volume. Defaults M=40, X=96.
        wp      Real WP genus-one volume. Defaults M=20, K=10, H=0.10.
        All six marks are labelled. The negative band is the negative ray.
        """)
        return
    end
    command = first(args)
    command in ("nodes","volume","wp") || error("expected nodes, volume or wp")
    degrees = Int[]
    opts = Dict{String,Float64}()
    allowed = command=="nodes" ? ("--tau","--bounds") :
              command=="wp" ? ("--order","--grid","--step") : ("--order","--cutoff")
    i = 2
    while i <= length(args)
        a = args[i]
        if a in allowed
            haskey(opts,a) && error("repeated option $a")
            i+1 <= length(args) || error("missing value for $a")
            opts[a] = parse(Float64,args[i+1])
            i += 2
            if a=="--bounds"
                i <= length(args) || error("--bounds needs both A and D")
                opts["D"] = parse(Float64,args[i])
                i += 1
            end
        elseif startswith(a,"--")
            error("unknown option $a, see --help")
        else
            push!(degrees,parse(Int,a))
            i += 1
        end
    end
    length(degrees)>0 && all(>(0),degrees) || error("expected positive integer degrees")
    all(x->isfinite(x) && x>0, values(opts)) || error("expected finite positive parameters")
    # Keep compilation of the WP solver out of the nodes command.
    Base.invokelatest(run_task,Val(Symbol(command)),degrees,opts)
end

function run_task(::Val{:nodes},degrees,opts)
    length(degrees)==1 || error("nodes needs one degree")
    n = only(degrees)
    xor(haskey(opts,"--bounds"),haskey(opts,"--tau")) || error("choose --tau or --bounds A D")
    D = get(opts,"D",1.)
    if haskey(opts,"--tau")
        tau = opts["--tau"]
        t = G1.logspan(n*tau/2)
    else
        A = opts["--bounds"]
        A<D || error("expected 0 < A < D")
        t = A>D/2 ? log1p((D-A)/A) : log(D)-log(A)
        tau = 2G1.aspect(t)/n
    end
    logs = G1.lognodes(n,t)
    @printf(stderr,"width=2, tau=%.15g, log(D/A)=%.15g\n",tau,t)
    println("j,height,X_j,log_X_j_over_D")
    for j in 0:n
        x = logs[j+1]
        @printf("%d,%.15g,%.16g,%.16g\n",j,j*tau,(j==0 && haskey(opts,"--bounds")) ? opts["--bounds"] : (x < -700 ? exp(log(D)+x) : D*exp(x)),x)
    end
    if !all(diff(exp.(logs)).>0) || iszero(exp(first(logs)))
        println(stderr,"Use log_X_j_over_D near rounded or underflowing contacts.")
    end
end

function run_task(::Val{:volume},degrees,opts)
    M = Int(get(opts,"--order",40))
    X = get(opts,"--cutoff",96.)
    println("n,V1_hyperbolic,fraction")
    for n in degrees
        v = G1.hyperbolic(n;order=M,cutoff=X)
        @printf("%d,%.15g,%.15g\n",n,v,v/G1.CATALAN)
        flush(stdout)
    end
end

function run_task(::Val{:wp},degrees,opts)
    M = Int(get(opts,"--order",20))
    K = Int(get(opts,"--grid",10))
    h = get(opts,"--step",.10)
    3<=K<=14 && .02<=h<=.3 && M>=2 || error("expected grid 3..14, step .02..3e-1, order ≥ 2")
    grid = G1.wp_grid(G1.gap_trees(),K,4.,h)
    println("n,V1_WP,fraction,grid_volume")
    for n in degrees
        v = G1.wp_volume(n,grid;order=M)
        @printf("%d,%.12g,%.12g,%.12g\n",n,v,v/grid.volume,grid.volume)
        flush(stdout)
    end
end

abspath(PROGRAM_FILE)==(@__FILE__) && main(ARGS)
