include("../../src/four_bands/StiefelFourBands.jl")
using .StiefelFourBands
using Test
using TOML

include("evaluate.jl")
include("theta.jl")
include("geometry.jl")
include("crossed.jl")
include("slits.jl")
include("glued.jl")
include("riemann_slits.jl")

@testset "Reusable TOML and offline plot" begin
    E=[-1.,0.,.10525,.10772,.35397,.37827,.94801,1.]
    m=synthesize(E,3)
    @test (m.m1,m.m2)==(1,2)
    @test elliptic_constants(m.T).mu ≈ .04496701750264 atol=2e-10
    mktempdir() do dir
        p=save_filter(joinpath(dir,"demo.toml"),m)
        loaded=load_filter(p)
        @test loaded.geom.e == m.geom.e
        @test evaluate(loaded,-.5).direct ≈ -.9578378141771894 atol=1e-9
        @test evaluate(loaded,.3+.2im).reciprocal ≈ .8080660716237286+.9963257216072002im atol=2e-9
        html=read(plot_filter(joinpath(dir,"demo.html"),loaded;samples=32),String)
        @test occursin("Plotly.newPlot",html)
        @test !occursin(r"<script\s+src=",html)
        @test occursin("body{margin:0;background:#ffffff",html)
        above_chart = first(split(html,"id=\"chart\"";limit=2))
        @test !occursin(r"(?i)<h1\b|степен|род\s+\d|μ",above_chart)
        spec=StiefelFourBands._figure(m;samples=32)
        layout=spec["layout"]
        @test !haskey(layout,"title")
        @test (layout["xaxis"]["title"],layout["yaxis"]["title"]) == ("x","r(x)")
        @test layout["paper_bgcolor"] == layout["plot_bgcolor"] == "#ffffff"
        @test isempty(get(layout,"shapes",[]))
        @test Set(k for k in keys(layout) if occursin(r"^[xy]axis",k)) == Set(["xaxis","yaxis"])
        @test length(spec["data"]) == 7  # four bands and three gaps on the same axes
        @test all(t -> t["name"] == "r(x)" && get(t,"xaxis","x") == "x" && get(t,"yaxis","y") == "y",spec["data"])
        @test all(tr->all(v->v===nothing || isfinite(v),tr["y"]) && issorted(tr["x"]),spec["data"])
        d=TOML.parsefile(p); d["T"]*=1.1
        open(io->TOML.print(io,d),p,"w")
        @test_throws Exception load_filter(p)
    end
end

@testset "Plot intervals and working band selection" begin
    f = load_filter(joinpath(@__DIR__,"../../data/four_bands/filter.toml"))
    fig(;kwargs...) = StiefelFourBands._figure(f;samples=16,kwargs...)
    intervals(spec) = [extrema(t["x"]) for t in spec["data"]]

    bands = fig(bands=[4,2])
    @test intervals(bands) == [(f.endpoints[3],f.endpoints[4]),(f.endpoints[7],f.endpoints[8])]
    for (t,b) in zip(bands["data"],(2,4))
        @test t["y"] == [wall_values(f,x,b).direct for x in t["x"]]
    end
    ymin,ymax = bands["layout"]["yaxis"]["range"]
    @test 0 < ymin < 1 < ymax && all(t -> all(y -> ymin <= y <= ymax,t["y"]),bands["data"])
    manual = fig(bands=[2,4],yrange=(-2,3))
    @test manual["layout"]["yaxis"]["range"] == [-2.0,3.0]
    @test manual["data"] == bands["data"]

    parts = fig(xranges=[(-0.2,-0.1),(-0.8,-0.4),(-0.6,-0.3)])
    @test intervals(parts) == [(-0.8,-0.3),(-0.2,-0.1)]
    @test all(t -> length(t["x"]) == 16,parts["data"])
    @test parts["layout"]["xaxis"]["range"] == [-0.8,-0.1]

    edge = f.endpoints[3]
    crossing = fig(xranges=[(edge-0.01,edge+0.001)])
    @test intervals(crossing) == [(edge-0.01,edge),(edge,edge+0.001)]
    clipped = fig(bands=[2,4],xranges=[(edge-0.01,edge+0.001)])
    @test intervals(clipped) == [(edge,edge+0.001)]
    @test clipped["layout"]["xaxis"]["range"] == [edge,edge+0.001]

    gap = fig(xranges=[(0.01,0.02)])
    curve = only(gap["data"])
    @test curve["y"] == [evaluate(f,x).direct for x in curve["x"]]
    exterior = fig(xranges=[(1.0,1.2)])
    @test intervals(exterior) == [(1.0,1.2)]
    @test_throws ArgumentError fig(bands=[5])
    @test_throws ArgumentError fig(bands=[1],xranges=[(0.01,0.02)])
    @test_throws ArgumentError fig(xranges=[(1,1)])
    @test_throws ArgumentError fig(xranges=[(0,Inf)])
end

@testset "Explicit vertical limits in gaps and at poles" begin
    f = pick_fourbands(.8im)
    fig(;kwargs...) = StiefelFourBands._figure(f;samples=16,kwargs...)
    # This branch is well outside the automatic vertical window. Keep points on
    # both sides of the requested window so the renderer can clip the curve.
    offset = fig(xranges=[(8,9)],yrange=[8.1,8.2])
    @test offset["layout"]["yaxis"]["range"] == [8.1,8.2]
    branch = only(offset["data"])
    @test branch["y"] == [x-1/(x+1)-1/(x-1) for x in branch["x"]]
    @test first(branch["y"]) < 8.1 < 8.2 < last(branch["y"])

    for logx in (false,true)
        window = logx ? log10.((0.94,1.07)) : (0.94,1.07)
        wide = fig(;xranges=[window],yrange=(-1000,1000),logx)
        @test wide["layout"]["yaxis"]["range"] == [-1000.0,1000.0]
        curve = only(wide["data"])
        ts = logx ? curve["customdata"] : curve["x"]
        logx && @test ts ≈ exp10.(curve["x"])
        i = only(findall(isnothing,curve["y"]))
        @test ts[i-1] < 1 < ts[i+1]
        @test curve["y"][i-1] > 0 > curve["y"][i+1]
    end
    for bad in ((1.0,), (0.0,1.0,2.0), (1,1), (2,1), (-Inf,1), (0,NaN))
        @test_throws ArgumentError fig(yrange=bad)
    end
end

@testset "Plot r(10^x) against the base-ten exponent" begin
    f = load_filter(joinpath(@__DIR__,"../../data/four_bands/filter.toml"))
    fig(;kwargs...) = StiefelFourBands._figure(f;samples=17,logx=true,kwargs...)
    default = fig()
    @test default["layout"]["xaxis"]["range"] == [log10(f.endpoints[3])-1,0.0]
    @test all(t -> all(isfinite,t["x"]) && all(>(0),t["customdata"]),default["data"])
    @test default["layout"]["yaxis"]["title"] == "r(10ˣ)"

    bands = fig(bands=[2,4],xranges=[(-3,0)])
    @test length(bands["data"]) == 2
    for (trace,b) in zip(bands["data"],(2,4))
        arguments = trace["customdata"]
        lo,hi = f.endpoints[2b-1:2b]
        @test extrema(trace["x"]) == (log10(lo),log10(hi))
        @test extrema(arguments) == (lo,hi)
        @test arguments ≈ exp10.(trace["x"])
        @test trace["y"] == [wall_values(f,t,b).direct for t in arguments]
    end

    # This degree-two filter also has an independent rational formula on t > 0.
    g = zolotarev_fourbands(.7im,2)
    sample = StiefelFourBands._figure(g;samples=17,logx=true,xranges=[(-3,-2),(-1,0)])
    @test sample["layout"]["xaxis"]["range"] == [-3.0,0.0]
    mu = elliptic_constants(g.T).mu
    for trace in sample["data"]
        xs = trace["x"]
        @test last(xs) <= -2 || first(xs) >= -1
        ts = exp10.(xs)
        expected = (1-mu^2)*(1+sqrt(g.q))^2 ./ (2 .* (ts .+ g.q ./ ts))
        @test trace["y"] ≈ expected rtol=2e-10
    end

    crossing = cubic_fourbands(-4.5:1:2.5)
    part = only(StiefelFourBands._figure(crossing;samples=17,logx=true,bands=[3],
                                        xranges=[(-4,0)])["data"])
    @test extrema(part["x"]) == (-4.0,log10(0.5))
    @test last(part["customdata"]) == 0.5
    @test_throws ArgumentError fig(bands=[1])
    @test_throws ArgumentError fig(xranges=[(-400,-350)])
    @test_throws ArgumentError fig(xranges=[(350,400)])
end

include("digits.jl")
include("period_input.jl")
include("other_bands.jl")
include("cubic_inverse.jl")
include("pick_periods.jl")
include("paper_filter.jl")
include("paper_inverse.jl")

@testset "Period input files and independently specified full matrix" begin
    example(name)=joinpath(@__DIR__,"../../data/four_bands",name)
    m=read_period_filter(example("periods-g3.toml"))
    @test m.endpoints ≈ load_filter(example("filter.toml")).endpoints atol=2e-11
    @test read_period_filter(example("periods-g2.toml")) isa PaperFilter
    @test read_period_filter(example("periods-g1.toml")) isa ZolotarevFourBands
    @test source_genus(read_period_filter(example("periods-g4.toml")))==4
    @test source_genus(read_period_filter(example("periods-g5.toml")))==5
    @test source_genus(read_period_filter(example("matrix-g5.toml")))==5
    @test cubic_fourbands(-4:3).mu == 9/16
    mktempdir() do dir
        path=joinpath(dir,"input.toml")
        p=period_parameters(m)
        d=Dict("genus"=>3,"tau_im"=>imag(p.tau),"omega"=>collect(eachrow(p.omega)))
        open(io->TOML.print(io,d),path,"w")
        @test read_period_filter(path).geom.e ≈ m.geom.e atol=2e-10
        d["omega33"]=1
        open(io->TOML.print(io,d),path,"w")
        @test_throws ArgumentError read_period_filter(path)
    end
end

@testset "Complete marked matrix entry point" begin
    f=zolotarev_fourbands(.7im,3)
    Y=StiefelFourBands._branch_omega(f.endpoints[[1,2,3,8]],128)
    @test only(Y) ≈ 3*.7/2 atol=2e-12
    @test filter_from_periods(.7im,im*Y).endpoints ≈ f.endpoints
    g=filter_from_periods(.7im,im*[1.05 .7;.7 1.8];split=(2,1,.25,.65))
    @test g.endpoints ≈ read_period_filter(joinpath(@__DIR__,"../../data/four_bands","periods-g2.toml")).endpoints
    L=folded_fourbands(.8im;scale=1.2,turning=2.1,odd_root=-2.7)
    @test filter_from_periods(.8im,folded_period_matrix(L)).endpoints ≈ L.endpoints atol=1e-7
    @test read_period_filter(joinpath(@__DIR__,"../../data/four_bands","matrix-g4.toml")).endpoints ≈ L.endpoints atol=1e-7
    @test_throws ArgumentError filter_from_periods(.7im,reshape([.73],1,1))
end
