@testset "A tree with free slits and attachments on both sides" begin
    glues = [(1,:left,2,0.6,4,2),(1,:right,4,0.55,3,1)]
    cuts = [(1,:left,5,0.3),(2,:right,1,0.35)]
    f = glued_filter(6,0.65;glues,cuts)
    @test f isa GluedFilter
    @test f.n == 13 && f.sizes == [6,4,3]
    @test source_genus(f) == 7
    @test length(f.endpoints) == 16 && all(>(0),diff(f.endpoints))
    # At a seam mouth the two vertical segments form a single band.
    @test f.targets == [-1,-1,1,1,-1,1,-1,1]
    @test f.counts == [1,5,1,3,4,6,3,3]
    μ = elliptic_constants(f.T).mu
    for (j,target) in enumerate(f.targets)
        a,b = f.endpoints[2j-1:2j]
        va,vb = (wall_values(f,x,j) for x in (a,b))
        @test abs(vb.height_tiles-va.height_tiles) ≈ f.counts[j] atol=1e-8
        @test abs(va.ripple) ≈ 1 atol=1e-8
        @test all(x->abs(evaluate(f,x).direct-target) <= μ+1e-9,range(a,b;length=9))
    end
    for (k,(parent,side,a,d,_,b)) in enumerate(glues)
        x = (side == :left ? -1 : 1)*(1-d/2)
        p = complex(x,a*f.T)
        q = complex(x,b*f.T)
        u,v = (glued_projection(f,parent,p;bank) for bank in (:above,:below))
        @test imag(u)>0 && imag(v)>0 && abs(u-v)>1e-9
        @test u ≈ glued_projection(f,k+1,q;bank=:below) atol=2e-8
        @test v ≈ glued_projection(f,k+1,q;bank=:above) atol=2e-8
    end
    # A free slit retains two distinct real prime ends above the same point.
    w = complex(0.8,f.T)
    x,y = (glued_projection(f,2,w;bank) for bank in (:above,:below))
    @test isreal(x) && isreal(y) && abs(x-y)>1e-9
    @test evaluate(f,x).direct ≈ evaluate(f,y).direct atol=2e-8

    # The third sheet starts three tiles later in the developed coordinate.
    for (i,shift) in ((1,0),(2,0),(3,3))
        w = 0.13+0.78im
        z = glued_projection(f,i,w)
        @test imag(z)>0
        @test glued_coordinate(f,z) ≈ w+im*shift*f.T atol=2e-7
        @test evaluate(f,conj(z)).direct ≈ conj(evaluate(f,z).direct) atol=2e-8
    end
    mktempdir() do dir
        p = save_filter(joinpath(dir,"glue.toml"),f)
        g = load_filter(p)
        @test g.glues == f.glues && g.cuts == f.cuts
        @test g.endpoints ≈ f.endpoints
        @test g.targets == f.targets && g.counts == f.counts
        @test length(StiefelFourBands._figure(g;bands=[2,6,8],samples=17)["data"]) == 3
        data = TOML.parsefile(p)
        for edit in (d->d["n"]+=1, d->d["glues"][1][2]="invalid",
                     d->d["cuts"][1][3]=false, d->d["endpoints"][2]+=0.01)
            d = deepcopy(data)
            edit(d)
            open(io->TOML.print(io,d),p,"w")
            @test_throws ArgumentError load_filter(p)
        end
    end
end

@testset "One sheet, nested attachments and fractional levels" begin
    one = glued_filter(4,0.6;cuts=[(1,:left,2,0.5),(1,:right,1,0.45)])
    ref = slit_filter(4,0.6;left=[(2,0.5)],right=[(1,0.45)])
    @test one.endpoints ≈ ref.endpoints atol=1e-8
    @test evaluate(one,0.2+0.4im).direct ≈ evaluate(ref,0.2+0.4im).direct atol=1e-8
    f = glued_filter(2,0.7;glues=[(1,:right,1.5,0.7,2,1.5),(2,:left,0.5,0.7,1,0.5)])
    @test f.n == 5 && source_genus(f) == 5
    @test sum(f.counts) == 2f.n
    p = complex(-0.65,0.5f.T)
    @test glued_projection(f,2,p;bank=:below) ≈ glued_projection(f,3,p;bank=:above) atol=2e-8
end

@testset "Invalid attachments and conflicts between free and glued cuts" begin
    for edge in ((2,:left,1,0.4,2,1), (1,:unknown,1,0.4,2,1),
                 (1,:left,0,0.4,2,1), (1,:right,1,0.4,2,2),
                 (1,:left,1,2.0,2,1), (1,:right,1.5,0.5,2,1))
        @test_throws ArgumentError glued_filter(3,0.6;glues=[edge])
    end
    glues = [(1,:left,2,0.75,2,1)]
    for cut in ((3,:right,1,0.2),(1,:left,2,0.4),(2,:right,1,1.25),(2,:left,1,0.3))
        @test_throws ArgumentError glued_filter(3,0.6;glues,cuts=[cut])
    end
end

@testset "Glued theta projection versus the two-sheet construction" begin
    f = glued_filter(5,.62;glues=[(1,:left,2,1.15,4,2)])
    old = crossed_fourbands(5,4,.62,.15;levels=(2,2))
    a,b,c = old.endpoints[[3,8,2]]
    k = (b-a)/(c-b)
    change(x) = (a*(1-x)+c*k*(1+x))/(1-x+k*(1+x))
    @test change.(f.endpoints) ≈ old.endpoints[[3:8;1:2]] atol=1e-9
    for z in (.2+.3im,-.5+.1im)
        @test evaluate(f,z).direct ≈ evaluate(old,change(z);method=:theta).direct atol=2e-8
    end
    s = riemann_surface(f)
    @test s.direction == [1,-1,1]
    result = riemann_projection(s,2,.13+.38im;details=true)
    @test max(result.coordinate_error,result.locus_error)<1e-9
    mktempdir() do dir
        path = save_glued_periods(joinpath(dir,"periods.toml"),s)
        t = load_glued_periods(path)
        @test t.omega ≈ s.omega
        @test riemann_projection(t,2,.13+.38im) ≈ result.x
        d = TOML.parsefile(path)
        d["omega"][1][1] += .1
        open(io->TOML.print(io,d),path,"w")
        @test_throws ArgumentError load_glued_periods(path)
    end
end

@testset "Axis hits a free cut and the branch point of a seam" begin
    f = glued_filter(3,.68;glues=[(1,:right,1,1.,2,1)],cuts=[(1,:left,2,1.3)])
    @test length(f.product.zeros) == length(f.product.poles) == 5
    tip = glued_projection(f,1,.68im)
    @test count(z->abs(z-tip)<1e-9,f.product.poles)==2
    for bank in (:above,:below)
        x = glued_projection(f,1,1.36im;bank)
        @test isreal(x) && minimum(abs,f.product.zeros .- x)<1e-10
    end
    @test_throws ArgumentError glued_projection(f,3,.1im)
    @test_throws ArgumentError glued_projection(f,1,2.0im;bank=:invalid)
    @test_throws ArgumentError evaluate(f,.45;method=:sc)
end
