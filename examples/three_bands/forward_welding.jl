include("../../src/three_bands/forward_half_strip.jl")
using .ForwardHalfStrip
using Printf

const usage = """
    julia --project=. examples/three_bands/forward_welding.jl [n mleft [epsilon wL wC wR [sigmaL sigmaR]]] [--order Q] [--point X Y]

    Construct the bands by sewing two rectangles to a half-strip. The exact even
    degree is n ≥ 8. mleft and floor(n/4)-mleft are positive tile counts.
    Defaults: n=8, mleft=1, epsilon=1/3, weights=(11,1,17), Fourier order 24.
    The default end of each seam is min(7, L), where L is its rectangle level.
    --point X Y also prints the chart address and R(X+iY) in the normalization at infinity.
    """

function run_forward(args)
    argv = collect(args)
    q = 24
    i = findfirst(==("--order"),argv)
    if !isnothing(i)
        i < length(argv) || throw(ArgumentError("--order needs a positive integer"))
        q = parse(Int,argv[i+1])
        deleteat!(argv,i:i+1)
    end
    point = nothing
    i = findfirst(==("--point"),argv)
    if !isnothing(i)
        i+2 <= length(argv) || throw(ArgumentError("--point needs X Y"))
        point = complex(parse(Float64,argv[i+1]),parse(Float64,argv[i+2]))
        deleteat!(argv,i:i+2)
    end
    length(argv) in (0,2,6,8) || throw(ArgumentError(usage))
    n,ml = isempty(argv) ? (8,1) : parse.(Int,argv[1:2])
    n>=8 && iseven(n) && 0<ml<n÷4 || throw(ArgumentError("need even n ≥ 8 and 0 < mleft < floor(n/4)"))
    err,wl,wc,wr = length(argv)>=6 ? parse.(Float64,argv[3:6]) : (1/3,11.,1.,17.)
    all(v -> isfinite(v) && v>0,(err,wl,wc,wr)) && err<wc ||
        throw(ArgumentError("need positive finite weights and 0 < epsilon < wC"))
    lambda = err/(wc-err)
    ratios = (wl/err-1,wr/err-1)
    all(>(lambda),ratios) || throw(ArgumentError("epsilon must give L > 1 in both rectangles"))
    levels = sqrt.(ratios ./ lambda)
    seams = length(argv)==8 ? Tuple(parse.(Float64,argv[7:8])) : min.(7.,levels)
    mr = n÷4-ml
    k = n÷2-n÷4
    f = forward_welding(ml,k,mr; levels,seams,lambda,order=q)
    @printf("n = %d, m_left = %d, k = %d, m_right = %d, epsilon = %.12g\n",n,ml,k,mr,err)
    for (name,(a,b)) in zip(("E_left","E_pass","E_right"),band_endpoints(f))
        @printf("%s = [%.17g, %.17g]\n",name,a,b)
    end
    @printf("log(left gap) = %.12g, log(right gap) = %.12g\n",band_log_gaps(f)...)
    @printf("order = %d per seam, circle residuals = %.3g, %.3g\n",q,seam_residuals(f)...)
    if !isnothing(point)
        pt = physical_point(f,point)
        println("chart = ",pt.chart,", from remote edge = ",pt.remote,", coordinate = ",pt.coordinate)
        println("R(z) = ",pt.value)
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    if "--help" in ARGS || "-h" in ARGS
        print(usage)
    else
        try
            run_forward(ARGS)
        catch err
            err isa InterruptException && rethrow()
            println(stderr,sprint(showerror,err))
            exit(1)
        end
    end
end
