include("../../src/four_bands/StiefelFourBands.jl")
using .StiefelFourBands
using Test
using TOML

include("evaluate.jl")
include("theta.jl")
include("geometry.jl")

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
        spec=StiefelFourBands._figure(m;samples=32)
        @test length(spec["data"])==22
        @test all(tr->all(v->v===nothing || isfinite(v),tr["y"]) && issorted(tr["x"]),spec["data"])
        d=TOML.parsefile(p); d["T"]*=1.1
        open(io->TOML.print(io,d),p,"w")
        @test_throws Exception load_filter(p)
    end
end

@testset "Plot intervals and working band selection" begin
    f = load_filter(joinpath(@__DIR__,"../../data/four_bands/filter.toml"))
    fig(;kwargs...) = StiefelFourBands._figure(f;samples=16,kwargs...)
    overview(spec) = filter(t -> t["xaxis"] == "x",spec["data"])

    bands = fig(bands=[4,2])
    @test [s["x0"] for s in bands["layout"]["shapes"] if s["type"]=="rect"] == f.endpoints[[3,7]]
    @test [bands["layout"]["xaxis$i"]["tickvals"] for i in 2:3] == [f.endpoints[3:4],f.endpoints[7:8]]
    @test count(t -> t["showlegend"],bands["data"]) == 2
    @test length(bands["data"]) == 8
    ymin,ymax = bands["layout"]["yaxis"]["range"]
    @test 0 < ymin < 1 < ymax && all(t -> all(y -> ymin <= y <= ymax,t["y"]),overview(bands))

    parts = fig(xranges=[(-0.2,-0.1),(-0.8,-0.4),(-0.6,-0.3)])
    top = overview(parts)
    @test extrema.(getindex.(top,"x")) == [(-0.8,-0.3),(-0.8,-0.3),(-0.2,-0.1),(-0.2,-0.1)]
    @test all(t -> length(t["x"]) == 16,parts["data"])
    @test top[1]["y"] == [wall_values(f,x,1).direct for x in top[1]["x"]]
    @test parts["layout"]["xaxis"]["range"] == [-0.8,-0.1]
    @test length(parts["layout"]["annotations"]) == 2

    edge = f.endpoints[3]
    crossing = fig(xranges=[(edge-0.01,edge+0.001)])
    @test length(overview(crossing)) == 4
    @test crossing["layout"]["xaxis2"]["tickvals"] == [edge,edge+0.001]
    clipped = fig(bands=[2,4],xranges=[(edge-0.01,edge+0.001)])
    @test length(overview(clipped)) == 2
    @test clipped["layout"]["xaxis"]["range"] == [edge,edge+0.001]

    gap = fig(xranges=[(0.01,0.02)])
    @test length(gap["data"]) == count(t -> t["showlegend"],gap["data"]) == 2
    @test !haskey(gap["layout"],"xaxis2") && isempty(gap["layout"]["shapes"])
    @test gap["layout"]["yaxis"]["domain"] == [0,1]
    exterior = fig(xranges=[(1.0,1.2)])
    @test all(t -> extrema(t["x"]) == (1.0,1.2),exterior["data"])
    @test_throws ArgumentError fig(bands=[5])
    @test_throws ArgumentError fig(bands=[1],xranges=[(0.01,0.02)])
    @test_throws ArgumentError fig(xranges=[(1,1)])
    @test_throws ArgumentError fig(xranges=[(0,Inf)])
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
