#!/usr/bin/env julia
include("../src/four_bands/StiefelFourBands.jl")

module FourBandsCLI
# Avoid compiling every solver when dispatching a single command. This setting
# applies only to the CLI. The numerical module above keeps normal optimization.
Base.Experimental.@compiler_options infer=no optimize=0
using ..StiefelFourBands
using Printf
using TOML

const USAGE = """
Julia multiband filter
  julia --project=. bin/fourbands.jl demo [options]
  julia --project=. bin/fourbands.jl polygon N T H1 H2 --levels M1 M2 [options]
  julia --project=. bin/fourbands.jl slits N T [--left LEVEL DEPTH]... [--right LEVEL DEPTH]... [options]
  julia --project=. bin/fourbands.jl glue N T [--glue-left P M D N_CHILD K]... [--glue-right P M D N_CHILD K]... [options]
  julia --project=. bin/fourbands.jl jacobian N T [slits and gluing options] [--map RE IM]... [--save-periods PATH]
  julia --project=. bin/fourbands.jl jacobian periods.toml [--sheet I] [--bank above|below] [--map RE IM]...
  julia --project=. bin/fourbands.jl cross N1 N2 T H [--level M | --levels M1 M2] [options]
  julia --project=. bin/fourbands.jl cross-solve N X1 X2 X3 X4 X5 X6 X7 X8 [--counts C1 C2 C3 C4] [options]
  julia --project=. bin/fourbands.jl solve N E0 E1 E2 E3 E4 E5 E6 E7 [options]
  julia --project=. bin/fourbands.jl load filter.toml [options]

  julia --project=. bin/fourbands.jl periods periods.toml [options]

  --plot PATH         Plot r(x) on white as PNG, SVG, or offline HTML (default four-bands.html)
  --log-x             Plot r(10^x), with exponents on the horizontal axis
  --xrange LEFT RIGHT Plot this displayed x interval; repeat for several disjoint intervals
                      With --log-x, e.g. -3 0 selects filter arguments from 0.001 to 1
  --yrange MIN MAX    Set the vertical axis limits, overriding automatic band zoom
  --bands B1 [B2 ...] Show only these working bands, numbered from 1 on the left (e.g. 2 4 or 2,4)
                      With --xrange, show only the parts of these bands inside the x ranges
  --save PATH         Save compact filter parameters as TOML
  --at RE IM          Evaluate both fractions, repeatable
  --method METHOD     theta for slits and glue. Other families use sc or theta for genus 3,
                      sc for genus 2, elliptic for genus 1, rational for genera 4 and 5
  --genus 1|2|3|5     Family for solve with prescribed endpoints (default 3)
  --levels M1 M2      Slit levels from the bottom, 0 < M1 < M2 < N (required for polygon)
                      T is the tile height; H1 and H2 are slit-tip abscissas in (-1,1)
  --sides S1 S2       Fix trim sides, above or below
  --order N           Numerical order (automatic for slits, glue and glued jacobian)
  --samples N         Number of samples per visible band or gap segment (default 241)

Slits in a rectangle of width 2 and height N*T
  --left LEVEL DEPTH  Cut from the left edge at height LEVEL*T
  --right LEVEL DEPTH Cut from the right edge at height LEVEL*T
                      Repeat in any order. LEVEL is an integer from 1 to N-1.
                      DEPTH is a length in (0,2). Opposing depths must sum to less than 2.
  --map RE IM         Compute X(w) by genus-g Riemann theta functions (repeatable)
  --bank above|below  Choose the slit bank for following --map queries (default above)
  --save-periods PATH Save the marked periods for later use with jacobian
  jacobian            Report periods and requested X(w) values without plotting

Glued rectangles (glue, slits or jacobian with N T)
  --glue-left  P M D N_CHILD K
  --glue-right P M D N_CHILD K
                      Attach a new rectangle with N_CHILD tiles to existing sheet P.
                      Cross the banks on the chosen side at levels M on P and K on
                      the new sheet, both of depth D. M and K must be interior
                      levels in tiles, with M-K integral. Repeat for more sheets.
                      Sheet 1 has N tiles. New sheets are numbered 2, 3, ... in order.
                      The degree is the total tile count over all sheets.
  --sheet I           Select a sheet for following --left, --right and --map options
                      (default 1). Gluing does not change it. Also valid with a
                      saved glued filter or a saved set of glued periods.
  julia --project=. bin/fourbands.jl glue 6 0.65 \\
      --glue-left 1 2 0.6 4 2 --glue-right 1 4 0.55 3 1 \\
      --left 5 0.3 --sheet 2 --right 1 0.35 --plot glued.png
  julia --project=. bin/fourbands.jl jacobian 4 0.65 --glue-left 1 2 0.6 3 2 \\
      --right 1 0.3 --sheet 2 --map 0.13 0.38 --save-periods glued-periods.toml

Alternating targets (+1,-1,+1,-1)
  cross               Glue two rectangles of heights N1*T and N2*T along left slits
                      ending at H in (-1,1). The degree is N1+N2
  --level M           Common slit level in tiles for cross (default min(N1,N2)/2)
  --levels M1 M2      For cross, 0 < Mj < Nj with M1-M2 integral
  cross-solve         Fit degree N to four bands with strictly increasing endpoints
  --counts C1 C2 C3 C4  Tile counts on the four bands with C1+C3 = C2+C4 = N
"""

function map_report(c,queries,matrixpath)
    if c isa SlitSurface
        println("genus=",source_genus(c),"   q=",c.direction,"   Ω=",c.omega)
        println("tips=",c.tips,"   checks=",c.diagnostics)
    else
        println("genus=",source_genus(c),"   direction=",c.direction,"   Ω=",c.omega)
        println("sizes=",c.sizes,"   checks=",c.diagnostics)
    end
    for (i,w,bank) in queries
        a = c isa SlitSurface ? riemann_projection(c,w;bank,details=true) :
                               riemann_projection(c,i,w;bank,details=true)
        c isa SlitSurface || print("sheet=",i,"   ")
        println("w=",w,"   bank=",bank,"   X(w)=",a.x,"   AJ residual=",a.locus_error,
                "   coordinate residual=",a.coordinate_error)
    end
    if !isnothing(matrixpath)
        if c isa SlitSurface
            d=Dict("omega"=>collect.(eachrow(c.omega)),"direction"=>c.direction)
            open(io->TOML.print(io,d;sorted=true),matrixpath,"w")
        else
            save_glued_periods(matrixpath,c)
        end
        println("Jacobian TOML: ",matrixpath)
    end
    nothing
end

function run(args)
    if isempty(args) || first(args) in ("-h","--help")
        print(USAGE)
        return
    end
    input=copy(args)
    poparg()=isempty(input) ? throw(ArgumentError("missing argument; use --help")) : popfirst!(input)
    command=poparg()
    command in ("demo","solve","polygon","slits","glue","jacobian","cross","cross-solve","load","periods") ||
        throw(ArgumentError("expected demo, solve, polygon, slits, glue, jacobian, cross, cross-solve, load, or periods"))
    from_dimensions = command=="jacobian" && !isempty(input) && !isnothing(tryparse(Int,first(input)))
    slit_command = command in ("slits","glue")
    degree=from_dimensions || slit_command || command in ("solve","polygon","cross-solve") ? parse(Int,poparg()) : 3
    tile_height = slit_command || from_dimensions ? parse(Float64,poparg()) : nothing
    glues = StiefelFourBands._GlueSpec[]
    cuts = StiefelFourBands._CutSpec[]
    sheet = 1
    max_sheet = 0
    polygon = command=="polygon" ? (parse(Float64,poparg()),parse(Float64,poparg()),parse(Float64,poparg())) : nothing
    crossed = command=="cross" ? (parse(Int,poparg()),parse(Int,poparg()),parse(Float64,poparg()),parse(Float64,poparg())) : nothing
    endpoints=command in ("solve","cross-solve") ? [parse(Float64,poparg()) for _ in 1:8] :
                                  [-1.,0.,.10525,.10772,.35397,.37827,.94801,1.]
    source=!from_dimensions && command in ("load","periods","jacobian") ? poparg() : nothing
    queries=Tuple{Int,ComplexF64,Symbol}[]
    bank=:above
    matrixpath=nothing
    plotpath="four-bands.html"; savepath=nothing; levels=nothing; sides=nothing
    counts=nothing
    genus=3; order=slit_command || from_dimensions ? nothing : 128; method=nothing; points=ComplexF64[]; samples=241
    bands = Int[]
    xranges = Tuple{Float64,Float64}[]
    logx = false
    yrange = nothing
    while !isempty(input)
        opt=poparg()
        if command=="jacobian" && !(opt in ("--map","--bank","--sheet"))
            from_dimensions && opt in ("--left","--right","--glue-left","--glue-right","--order","--save-periods") ||
                throw(ArgumentError("unexpected option $opt for jacobian"))
        end
        command=="periods" && opt in ("--sides","--levels") && throw(ArgumentError("set slit levels and sides in the period file"))
        if command=="load" && opt in ("--levels","--sides","--order")
            throw(ArgumentError("$opt applies to synthesis only"))
        end
        if opt=="--plot"
            plotpath=poparg()
        elseif opt=="--log-x"
            logx=true
        elseif opt=="--xrange"
            push!(xranges,(parse(Float64,poparg()),parse(Float64,poparg())))
        elseif opt=="--yrange"
            bounds = (parse(Float64,poparg()),parse(Float64,poparg()))
            yrange = StiefelFourBands._plot_range(bounds,opt)
        elseif opt=="--bands"
            (isempty(input) || startswith(first(input),"--")) &&
                throw(ArgumentError("--bands needs at least one band number"))
            while !isempty(input) && !startswith(first(input),"--")
                append!(bands,parse.(Int,split(poparg(),',')))
            end
        elseif opt=="--save"
            savepath=poparg()
        elseif opt=="--at"
            push!(points,complex(parse(Float64,poparg()),parse(Float64,poparg())))
        elseif opt=="--map"
            push!(queries,(sheet,complex(parse(Float64,poparg()),parse(Float64,poparg())),bank))
        elseif opt=="--bank"
            bank=Symbol(poparg())
            bank in (:above,:below) || throw(ArgumentError("--bank expects above or below"))
        elseif opt=="--save-periods"
            matrixpath=poparg()
        elseif opt=="--method"
            method=Symbol(poparg())
            method in (:theta,:sc,:elliptic,:rational) || throw(ArgumentError("expected --method theta, sc, elliptic or rational"))
        elseif opt in ("--left","--right")
            slit_command || from_dimensions || throw(ArgumentError("$opt requires a slit rectangle"))
            push!(cuts,(sheet,opt=="--left" ? :left : :right,parse(Int,poparg()),parse(Float64,poparg())))
        elseif opt in ("--glue-left","--glue-right")
            slit_command || from_dimensions || throw(ArgumentError("$opt requires glue, slits or jacobian N T"))
            side = opt=="--glue-left" ? :left : :right
            push!(glues,(parse(Int,poparg()),side,parse(Float64,poparg()),parse(Float64,poparg()),
                         parse(Int,poparg()),parse(Float64,poparg())))
        elseif opt=="--sheet"
            slit_command || command in ("load","jacobian") || throw(ArgumentError("--sheet requires a glued filter"))
            sheet=parse(Int,poparg())
            sheet>=1 || throw(ArgumentError("sheet numbering starts at 1"))
            max_sheet=max(max_sheet,sheet)
        elseif opt=="--sides"
            (slit_command || command in ("cross","cross-solve")) && throw(ArgumentError("--sides does not apply to $command"))
            sides=(Symbol(poparg()),Symbol(poparg()))
        elseif opt=="--genus"
            command=="solve" || throw(ArgumentError("--genus applies to solve; period files specify their own genus"))
            genus=parse(Int,poparg())
            genus in (1,2,3,5) || throw(ArgumentError("supported genera: 1, 2, 3 and 5"))
        elseif command=="cross" && opt in ("--level","--levels")
            isnothing(levels) || throw(ArgumentError("specify either --level M or --levels M1 M2 once"))
            m1=parse(Float64,poparg())
            levels=(m1,opt=="--level" ? m1 : parse(Float64,poparg()))
        elseif opt=="--level"
            throw(ArgumentError("--level applies only to cross"))
        elseif opt=="--levels"
            command=="cross-solve" && throw(ArgumentError("use --counts C1 C2 C3 C4 for cross-solve"))
            slit_command && throw(ArgumentError("use --left or --right followed by LEVEL DEPTH for $command"))
            levels=(parse(Int,poparg()),parse(Int,poparg()))
        elseif opt=="--counts"
            command=="cross-solve" || throw(ArgumentError("--counts applies only to cross-solve"))
            isnothing(counts) || throw(ArgumentError("specify --counts only once"))
            counts=Tuple(parse(Int,poparg()) for _ in 1:4)
        elseif opt=="--order"
            order=parse(Int,poparg())
        elseif opt=="--samples"
            samples=parse(Int,poparg())
        else
            throw(ArgumentError("unknown option $opt"))
        end
    end
    glued = command=="glue" || !isempty(glues)
    if glued
        max_sheet<=1+length(glues) || throw(ArgumentError("no sheet $max_sheet in the glued filter"))
    elseif from_dimensions || command=="slits"
        max_sheet==0 || throw(ArgumentError("--sheet requires glue or a --glue-left/--glue-right option"))
        from_dimensions && !isnothing(order) && throw(ArgumentError("--order requires a gluing option with jacobian"))
        left = [(m,d) for (_,s,m,d) in cuts if s==:left]
        right = [(m,d) for (_,s,m,d) in cuts if s==:right]
    end
    if from_dimensions
        surface = glued ? glued_surface(degree,tile_height;glues,cuts,order) :
                          riemann_surface(degree,tile_height;left,right)
        return map_report(surface,queries,matrixpath)
    elseif command=="jacobian"
        d=TOML.parsefile(source)
        if get(d,"family",nothing)=="glue-periods"
            surface=load_glued_periods(source)
            max_sheet<=length(surface.sizes) || throw(ArgumentError("no sheet $max_sheet in the saved periods"))
            return map_report(surface,queries,nothing)
        end
        max_sheet==0 || throw(ArgumentError("--sheet requires glued periods"))
        Set(keys(d))==Set(["omega","direction"]) ||
            throw(ArgumentError("jacobian expects a TOML file with omega and direction"))
        rows=d["omega"]
        rows isa Vector && !isempty(rows) &&
            all(row->row isa Vector && length(row)==length(rows) &&
                all(t->t isa Real && !(t isa Bool),row),rows) &&
            d["direction"] isa Int || throw(ArgumentError("invalid omega or direction"))
        return map_report(riemann_surface(reduce(vcat,permutedims.(rows)),d["direction"]),queries,nothing)
    end
    if !isnothing(matrixpath)
        any(p->!isnothing(p) && abspath(p)==abspath(matrixpath),(plotpath,savepath,source)) &&
            throw(ArgumentError("use a distinct path for the marked periods"))
    end
    samples >= 16 || throw(ArgumentError("--samples must be at least 16"))
    if savepath !== nothing && abspath(savepath)==abspath(plotpath)
        throw(ArgumentError("use different paths for the filter and the plot"))
    end
    source !== nothing && abspath(source)==abspath(plotpath) &&
        throw(ArgumentError("plot path overlaps saved filter"))
    genus!=3 && (levels!==nothing || sides!==nothing) && throw(ArgumentError("--levels and --sides apply to the genus-three inverse"))
    model = if command=="periods"
        read_period_filter(source;order)
    elseif command=="polygon"
        isnothing(levels) && throw(ArgumentError("polygon requires --levels M1 M2"))
        solve_polygon(degree,levels...,polygon...;order,sides=something(sides,(:above,:above)))
    elseif slit_command
        isnothing(method) || method==:theta || throw(ArgumentError("$command supports only --method theta"))
        glued ? glued_filter(degree,tile_height;glues,cuts,order) : slit_filter(degree,tile_height;left,right,order)
    elseif command=="cross"
        isnothing(levels) ? crossed_fourbands(crossed...;order) : crossed_fourbands(crossed...;levels,order)
    elseif command=="cross-solve"
        synthesize_crossed(endpoints,degree;counts,order)
    elseif command=="load"
        load_filter(source)
    elseif genus==5
        degree==3 || throw(ArgumentError("the explicit genus-five inverse requires degree 3"))
        cubic_fourbands(endpoints)
    elseif genus==1
        zolotarev_fourbands(endpoints,degree)
    elseif genus==2
        paper_fourbands(endpoints,degree;order)
    else
        synthesize(endpoints,degree;levels,sides,order)
    end
    if command=="load" && max_sheet>0
        model isa GluedFilter || throw(ArgumentError("--sheet requires a glued filter"))
        max_sheet<=1+length(model.glues) || throw(ArgumentError("no sheet $max_sheet in the saved filter"))
    end
    c=StiefelFourBands._plot_amplitude(model)
    if model isa FilterModel
        println("genus=3   m=(",model.m1,", ",model.m2,")   trims=",model.trims,"   sides=",model.sides)
        command=="periods" && println("Ω = ",period_parameters(model).omega)
        println("checks: ",model.diagnostics)
    elseif model isa CrossedFourBands
        println("genus=3   cross (+1,-1,+1,-1)   N1=",model.n1,"   N2=",model.n2,
                "   T=",model.T,"   H=",model.h,"   levels=",model.levels)
        println("checks: ",model.diagnostics)
    elseif model isa SlitFilter
        println("genus=",source_genus(model),"   slits   left=",model.left,
                "   right=",model.right,"   order=",model.order)
        println("checks: ",model.diagnostics)
    elseif model isa GluedFilter
        println("genus=",source_genus(model),"   sheets=",1+length(model.glues),"   order=",model.order)
        println("targets=",model.targets,"   counts=",model.counts)
        println("checks: ",model.diagnostics)
    elseif model isa PaperFilter
        println("genus=2   m=",model.m,"   Ω = ",model.omega)
    elseif model isa ZolotarevFourBands
        println("genus=1   Ω₁₁ = ",model.H/2)
    elseif model isa FoldedFourBands
        println("genus=4   cubic rational function")
    else
        println("genus=5   cubic rational function")
    end
    @printf("n=%d   τ=%.13gi   μ=%.13g   log μ=%.13g\n",model.n,model.T,c.mu,c.log_mu)
    println("endpoints: ",model.endpoints)
    has_cuts = model isa Union{SlitFilter,GluedFilter}
    if !isempty(queries) || !isnothing(matrixpath)
        has_cuts || throw(ArgumentError("--map and --save-periods require slit or glued rectangles"))
        map_report(riemann_surface(model),queries,matrixpath)
    end
    has_curve = model isa Union{FilterModel,CrossedFourBands}
    methods = has_cuts ? (:theta,) : has_curve ? (:sc,:theta) :
              model isa PaperFilter ? (:sc,) : model isa ZolotarevFourBands ? (:elliptic,) : (:rational,)
    isnothing(method) && (method = first(methods))
    method in methods || throw(ArgumentError("evaluation methods for this filter: $methods"))
    savepath!==nothing && !(has_curve || has_cuts) &&
        throw(ArgumentError("compact --save supports genus 3, slits and glue"))
    source!==nothing && savepath!==nothing && command=="periods" && abspath(source)==abspath(savepath) &&
        throw(ArgumentError("saved filter would overwrite the input periods"))
    curve = has_curve && method==:theta && any(z->!isreal(z),points) ? ThetaCurve(model.geom) : nothing
    for z in points
        v=isnothing(curve) ? evaluate(model,z;method) : evaluate(model,z;method,curve)
        println("x=",z,"   r=",v.direct,"   r*=",v.reciprocal)
    end
    (; plotpath, savepath, model, samples, bands=isempty(bands) ? nothing : bands, xranges, logx, yrange)
end

try
    result = run(ARGS)
    if result !== nothing
        path = result.plotpath
        fig = StiefelFourBands._figure(result.model;samples=result.samples,bands=result.bands,
                                       xranges=result.xranges,logx=result.logx,yrange=result.yrange)
        isnothing(result.savepath) || println("TOML: ",save_filter(result.savepath,result.model))
        ext = lowercase(splitext(path)[2])
        if ext in (".png", ".svg")
            import PlotlyKaleido
            if Sys.islinux()
                # Use the fonts shipped with the Linux Kaleido launcher, also on headless hosts.
                bundle = PlotlyKaleido.Kaleido_jll.artifact_dir
                withenv("FONTCONFIG_PATH"=>joinpath(bundle,"etc","fonts"),
                        "XDG_DATA_HOME"=>joinpath(bundle,"xdg")) do
                    PlotlyKaleido.start(mathjax=false)
                end
            else
                PlotlyKaleido.start(mathjax=false)
            end
            # Render before opening the destination so a failed export preserves it.
            image = IOBuffer()
            PlotlyKaleido.savefig(image, fig; format=ext[2:end], width=1200,
                                  height=680, scale=ext==".png" ? 2 : 1)
            write(path, take!(image))
            println("Image: ", abspath(path))
        else
            println("HTML: ",StiefelFourBands._write_plot_html(path,fig))
        end
    end
catch ex
    ex isa InterruptException && rethrow()
    println(stderr,sprint(showerror,ex))
    exit(1)
end

end # module FourBandsCLI
