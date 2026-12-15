@testset "Marked slit periods and even theta constants" begin
    S = StiefelFourBands
    cuts = [(3,.35),(5,.30),(2,.35),(4,.45),(1,.25)]
    for g in 1:6
        f = slit_filter(6,.65;left=cuts[1:min(g-1,2)],right=cuts[3:g-1])
        p = S._slit_periods(f)
        q = p.direction
        @test q == min(g,3)
        @test p.period_error < 2e-11
        @test p.omega[q,q] ≈ f.n*f.T/2 atol=2e-11
        if g==5
            @test p.omega[:,q] ≈ [.325,.975,1.95,1.30,.65] atol=2e-11
        end
        c = riemann_surface(f)
        h = c.diagnostics.hyperelliptic
        @test c.branch_aj ≈ p.branch_aj atol=2e-12
        @test h.nonzeros == binomial(2g+2,g+1)÷2
        @test h.nulls+h.nonzeros == 2^(g-1)*(2^g+1)
        @test h.local_nulls == (g-1)*(g-2)÷2
        @test h.max_null < 2e-11 && h.max_null_squared < 2e-12
        @test h.min_nonzero > 1e-6

        if g in (1,3,5)
            for x in (.12+.07im,-.32+.35im,(p.e[1]+p.e[2])/2)
                v = S._slit_abel(p,x)
                w = slit_coordinate(f,x)
                @test 4v[q]-1+im*f.n*f.T ≈ w atol=2e-9
                result = riemann_projection(c,w;details=true)
                @test result.v ≈ v atol=2e-9
                @test result.x ≈ x atol=2e-9
                @test max(result.locus_error,result.coordinate_error) < 2e-9
            end
        end
        if g==3
            old = ThetaCurve(S.geometry(p.e))
            @test p.omega ≈ old.omega atol=2e-11
            @test p.coefficients ≈ old.coefficients atol=2e-11
            ch = ([1,0,1],[0,1,1])
            z = [.28+.71im,-.37+.2im,.41-.6im]
            for v in (z,z+[2,-1,0]+im*p.omega*[1,-2,1])
                a,b = S.theta_value_gradient(old,v,ch;scaled=true)
                r = S._riemann_theta(p.omega,v,ch)
                @test r.value ≈ a atol=2e-12
                @test r.gradient ≈ b atol=2e-11
            end
            @test_throws ArgumentError S._riemann_theta(p.omega,z,ch;maxterms=1)
        elseif g==4
            perturbed = copy(p.omega)
            perturbed[1,2] += .001
            perturbed[2,1] += .001
            bad = hyperelliptic_report(perturbed)
            @test bad.max_null > 1e-5 && bad.max_null_squared > 1e-8
            @test_throws S.GeometryError S._check_slit_nulls(bad)
        end
    end
    product = hyperelliptic_report([1. 0. 0.;0. 1. 0.;0. 0. 1.])
    @test product.max_null < 1e-12 && product.min_nonzero < 1e-12
    @test_throws S.GeometryError S._check_slit_nulls(product)
    @test_throws ArgumentError hyperelliptic_report([1. 0.;.1 1.])
    @test_throws ArgumentError hyperelliptic_report([1. 2.;2. 1.])
end

@testset "Theta synthesis from dimensions, inverse sheets and critical points" begin
    S = StiefelFourBands
    for (n,T,left,right) in (
            (1,.7,[],[]),
            (5,.45,[(2,.3)],[]),
            (9,.35,[],[(4,.6),(2,.8)]),
            (5,.5,[(1,.4),(3,.6)],[(3,.7)]),
            (6,.65,[(3,.35),(5,.30)],[(2,.35),(4,.45)]))
        c = riemann_surface(n,T;left,right)
        g = source_genus(c)
        f = slit_filter(n,T;left,right)
        @test c.diagnostics.unknowns == (g-1)*(5g-6)÷2
        @test c.diagnostics.system_error < 2e-11
        @test c.diagnostics.tip_error < 2e-10
        @test c.omega ≈ S._slit_periods(f).omega atol=5e-11
        for w in (.13+.38im, .4+.5im*n*T, -1., -1+im*n*T, 1+im*n*T)
            @test riemann_projection(c,w) ≈ slit_projection(f,w) atol=2e-10
        end
        for (i,t) in enumerate(c.tips)
            u = complex(i<c.direction ? -1. : 1.,imag(t))
            j = i<c.direction ? c.direction-i : i+1
            w = (t+u)/2
            for bank in (:above,:below)
                # Compare on the exact input level of the independent reference.
                y = round(imag(t)/T)*T
                @test riemann_projection(c,w;bank) ≈ slit_projection(f,complex(real(w),y);bank) atol=2e-10
                @test riemann_projection(c,u;bank) ≈ f.endpoints[2j+((bank==:above)==(j>c.direction))] atol=2e-10
            end
            @test riemann_projection(c,t;bank=:above) ≈ riemann_projection(c,t;bank=:below) atol=2e-10
        end
        if g==5
            from_matrix = riemann_surface(c.omega,c.direction)
            @test from_matrix.tips ≈ c.tips atol=2e-12
            @test riemann_projection(from_matrix,-.825+1.95im;bank=:above) ≈ -.095188187646284 atol=1e-10
            @test riemann_projection(from_matrix,-.825+1.95im;bank=:below) ≈ -.031463047920368 atol=1e-10
            @test slit_projection(f,.13+.38im;method=:riemann) ≈ riemann_projection(c,.13+.38im) atol=2e-10
            @test_throws ArgumentError riemann_projection(c,.3im;bank=:none)
            @test_throws ArgumentError riemann_projection(c,-1.01+.8im)
            @test_throws ArgumentError riemann_surface(c.omega,0)
        end
    end
    @test_throws ArgumentError riemann_surface(4,.3;left=[(2,1.)],right=[(2,1.)])
    @test_throws ArgumentError riemann_surface(4,.3;left=[(0,.1)])
end

@testset "Period system analytic Jacobian by directional differences" begin
    S = StiefelFourBands
    L = S._slit_layout(2,[1.,0.,1.4],[.4,0.,-.5],2.5)
    x = S._slit_initial(L)
    fun(y) = S._slit_residual(L,y,S._slit_matrix(L,y))
    J = last(fun(x))
    for k in 1:L.n
        h = zeros(L.n)
        h[k] = 2e-6
        @test (first(fun(x+h))-first(fun(x-h)))/(2h[k]) ≈ J[:,k] atol=2e-8
    end
end
