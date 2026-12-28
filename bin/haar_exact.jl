# The exact pushforward of Haar SU(6) to one labelled real chamber.
# Uses only Julia Base. See the accompanying note for the normalization.
module HaarExact

export expression, enclosure, haar_density
const Q = Rational{BigInt}

# Read decimals as written, not via a binary floating-point conversion.
function asrational(s::AbstractString)
    parts = split(strip(s), '/')
    if length(parts)==2
        n,d = parse.(BigInt,parts)
        d!=0 || throw(ArgumentError("zero denominator"))
        return n//d
    end
    m = match(r"^([+-]?)([0-9]*)(?:\.([0-9]*))?(?:[eE]([+-]?[0-9]+))?$",strip(s))
    isnothing(m) && throw(ArgumentError("invalid rational or decimal: $s"))
    frac = something(m[3],"")
    digits = m[2]*frac
    isempty(digits) && throw(ArgumentError("invalid decimal: $s"))
    k = parse(Int,something(m[4],"0"))-length(frac)
    n = parse(BigInt,m[1]*digits)
    n*big(10)^max(k,0)//big(10)^max(-k,0)
end
asrational(x::Union{Integer,Rational,AbstractFloat}) = Q(x)

# Coefficient of (z-x_i)^(-a) in the principal part of 1/P(z).
function residues(x)
    c = zeros(Q,5,6)
    for i=1:5
        v=Q[1,0,0,0,0,0]
        for j=1:5
            i==j && continue
            d=x[i]-x[j]
            u=[binomial(m+5,5)*(-1)^m/d^(m+6) for m=0:5]
            v=[sum(u[1+m]*v[k-m] for m=0:k-1) for k=1:6]
        end
        c[i,:] .= reverse(v)
    end
    c
end

"""
    expression(A,B,C)

Exact coefficients (constant, logs) of
(constant + sum(v*log(r) for (r,v) in logs))/pi^4.
Pass rationals or strings for exact input. Floating inputs mean their exact
binary values. The marked points are (0,A,B,C,1,∞) in cyclic order.
"""
function expression(A,B,C)
    x=Q[0,asrational(A),asrational(B),asrational(C),1]
    all(isfinite,x) && all(>(0),diff(x)) ||
        throw(ArgumentError("expected 0 < A < B < C < 1"))
    delta=prod(x[j]-x[i] for i=1:4 for j=i+1:5)
    prefactor=delta^2/48   # each unordered pair occurs twice
    c=residues(x)
    h=cumsum([zero(Q); [big(1)//k for k=34:-1:25]])
    constant=zero(Q)
    logs=Dict{Q,Q}()
    for i=1:4, j=i+1:5
        r=x[j]-x[i]
        terms=zeros(Q,11)
        for a=1:6,b=1:6
            k=a+b-2
            terms[k+1]+=c[i,a]*c[j,b]*((-1)^(a-1)*binomial(k,a-1))
        end
        for k=0:10
            v=terms[k+1]*binomial(34,k)*prefactor*r^(34-k)
            constant+=v*h[k+1]
            logs[r]=get(logs,r,zero(Q))+v
        end
    end
    # The polynomial r^34 is annihilated by the two divided differences.
    @assert sum(values(logs))==0
    filter!(p->first(p)!=1 && last(p)!=0,logs)
    (;constant, logs)
end

# At working precision all integers in the expression convert exactly.
# Only MPFR division, log, multiplication, addition and pi need rounding.
integerbits(x::Q)=max(ndigits(numerator(x);base=2),ndigits(denominator(x);base=2))
function bound(e,lower)
    mode=lower ? RoundDown : RoundUp
    opposite=lower ? RoundUp : RoundDown
    setrounding(BigFloat,mode) do
        s=BigFloat(numerator(e.constant))/BigFloat(denominator(e.constant))
        for (r,v) in e.logs
            t=setrounding(BigFloat,v>0 ? mode : opposite) do
                log(BigFloat(numerator(r))/BigFloat(denominator(r)))
            end
            s+=(t*BigFloat(numerator(v)))/BigFloat(denominator(v))
        end
        den=setrounding(BigFloat,opposite) do
            p=BigFloat(pi,opposite)
            p2=p*p
            p2*p2
        end
        # The integral defining the density is strictly positive.
        max(s,zero(BigFloat))/den
    end
end

"""
    enclosure(e; bits=160)

Outward-rounded MPFR bounds for an exact expression. Returns a named tuple
(lower, upper, workbits). Use in a single thread, since this temporarily
changes the BigFloat precision and rounding mode.
"""
function enclosure(e;bits::Integer=160)
    bits>=8 || throw(ArgumentError("expected at least 8 bits"))
    p=max(Int(bits)+32,integerbits(e.constant))
    for (r,v) in e.logs
        p=max(p,integerbits(r),integerbits(v))
    end
    while true
        ans=setprecision(BigFloat,p) do
            lo,hi=bound(e,true),bound(e,false)
            0<=lo<=hi && isfinite(hi) || error("invalid interval")
            if lo>0 && hi-lo<=ldexp(lo,-Int(bits))
                return (;lower=lo, upper=hi, workbits=p)
            end
            nothing
        end
        !isnothing(ans) && return ans
        p=Base.checked_mul(p,2)
    end
end

function haar_density(A,B,C;bits=160)
    ans=enclosure(expression(A,B,C);bits)
    setprecision(BigFloat,Int(bits)) do
        (ans.upper+ans.lower)/2
    end
end

function main(args)
    if "-h" in args || "--help" in args
        println("julia --project=. bin/haar_exact.jl A B C [--bits N] [--exact]")
        println("Example: julia --project=. bin/haar_exact.jl 1/4 0.5 3/4 --exact")
        println("Density with respect to dA dB dC in the chamber (0,A,B,C,1,∞).")
        return
    end
    bits=160
    exact=false
    coords=String[]
    i=1
    while i<=length(args)
        if args[i]=="--bits"
            i+=1
            i<=length(args) || error("--bits needs an integer")
            bits=parse(Int,args[i])
        elseif args[i]=="--exact"
            exact=true
        else
            push!(coords,args[i])
        end
        i+=1
    end
    length(coords)==3 || error("expected A B C, see --help")
    e=expression(coords...)
    b=enclosure(e;bits)
    println("density = ",setprecision(()->(b.upper+b.lower)/2,BigFloat,bits))
    println("working bits = ",b.workbits)
    if exact
        println("pi^4 times the density")
        println("  ",e.constant)
        for (r,v) in sort!(collect(e.logs);by=first)
            println("  + (",v,") * log(",r,")")
        end
    end
end

abspath(PROGRAM_FILE)==(@__FILE__) && main(ARGS)
end
