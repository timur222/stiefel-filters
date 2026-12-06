# Circle welding of the doubled rectangles for the (1, 1, 0.5) example.
# The contact-product and seam-density solvers are used only in the verification.
module CircleContactReference
include("explicit_weighted.jl")
end
using .CircleContactReference.StiefelFourBands
using LinearAlgebra, Printf
const CW = StiefelFourBands

# x=(1+sn(K(2s-1),k))/2, with K'/K=2L. At L>8, the k² correction
# is below Float64 resolution on the real seam and on the tested collar.
function sphere_x(s,L)
    L>8 && return sinpi(s/2)^2
    (1+CW.elliptic_value(2s-1,2L))/2
end

function circle_geometry(n,m)
    n>=4 && 0<m<n || throw(ArgumentError("expected n ≥ 4 and 0 < m < n"))
    blocks=map(width -> CW._weld_block(0.1,width,isodd(m)), (1.,2.))
    L=(m*blocks[1].T/2,(n-m)*blocks[2].T/2)
    transition=blocks[1].edge \ blocks[2].edge
    h(s)=first(CW._weld_edge(blocks[2],blocks[1],transition,s))
    a=real(sphere_x(h(1.),L[1]))
    function gamma(t)
        t==0 && return 0.
        abs(t)==Float64(π) && return t
        x=sin(t/2)^2
        s=CW._weld_bisect(v->real(sphere_x(v,L[2])),x,0.,1.,true)
        r=clamp(real(sphere_x(h(s),L[1]))/a,0.,1.)
        copysign(2asin(sqrt(r)),t)
    end
    (;L,a,blocks,gamma,tiles=(m,n-m))
end

function circle_maps(g,p,N)
    isodd(N) && N>2p+1 || error("use an odd sample count greater than 2p+1")
    modes=-(N÷2):(N÷2)
    t=2π .* collect(modes) ./ N
    gamma=g.gamma.(t)
    A=zeros(N,2p+1)
    target=zeros(N)
    for (row,r) in enumerate(modes)
        weight=sqrt(max(1,abs(r)))
        for j in 0:p
            # The imaginary parts cancel by reflection in the real axis.
            A[row,j+1]=weight*sum(cos.(j.*gamma.-r.*t))/N
        end
        -p<=r<0 && (A[row,p+1-r]=-weight)
        r==1 && (target[row]=weight)
    end
    coeff=A\target
    (;inside=coeff[1:p+1],outside=coeff[p+2:end])
end

# Common additive shift makes the image of the centre of the first disk zero.
inner(F,u)=u*evalpoly(u,@view F.inside[2:end])
outer(F,v)=v-F.inside[1]+evalpoly(inv(v),F.outside)/v

# Near infinity store the small root of J(u)=x rather than forming x.
function corner_root(k,a,side)
    inverse=(a*k)/((a-1)*k-side)
    inverse/(1+sqrt(1-inverse^2))
end

function physical_marks(g,F)
    k1,k2=map(L -> BigFloat(CW._weld_outer(L).q),g.L)
    ua,ub=(corner_root(k1,g.a,side) for side in (-1,1))
    ve,vd=(corner_root(k2,1,side) for side in (-1,1))
    A,B=inner(F,ua),inner(F,ub)
    E,D=outer(F,inv(ve)),outer(F,inv(vd))
    chi=(B-A)*(D-E)/((D-A)*(B-E))
    k=chi/(1+sqrt(1-chi))^2
    (;A,B,D,E,k)
end

function physical_input(Z,marks)
    (;A,B,E,k)=marks
    t=(Z-A)*(B-E)/((Z-E)*(B-A))
    k*(1+k-2t)/(2k*t-1-k)
end

# For an interior point use the argument principle to identify its chart. The
# quadrature is for verification away from the seam; it can request refinement.
function disk_root(coeff,panels)
    derivative=[k*coeff[k+1] for k in 1:(length(coeff)-1)]
    count=moment=zero(complex(coeff[1]))
    for j in 1:panels
        t=cispi(2*(j-0.5)/panels)
        weight=t*evalpoly(t,derivative)/evalpoly(t,coeff)
        count+=weight
        moment+=t*weight
    end
    abs(count/panels-1)<1e-6 || return nothing
    seed=-coeff[1]/coeff[2]
    u=abs(seed)<0.6 ? seed : moment/panels
    for _ in 1:20
        step=evalpoly(u,coeff)/evalpoly(u,derivative)
        u-=step
        abs(step)<=1e-17*max(abs(u),eps(BigFloat)) && abs(u)<1 && return u
    end
    nothing
end

function auxiliary_coordinate(marks,z)
    (;A,B,E,k)=marks
    t=(z+k)*(1+k)/(2k*(z+1))
    ratio=t*(B-A)/(B-E)
    (A-ratio*E)/(1-ratio)
end

function rectangle_address(g,j,u)
    x=(2-u-inv(u))/4
    a=j==1 ? g.a : 1.
    local_rect=CW._weld_outer(g.L[j])
    modulus=BigFloat(local_rect.q)
    point=modulus*(2a*x-1)
    j==1 && (point=conj(point))
    imag(point)>0 || error("point outside the selected physical half")
    remote=abs(point)>sqrt(modulus)
    arg=remote ? inv(point) : point/modulus
    elliptic=arg*CW._zolo_rf(1-arg^2,1-(modulus*arg)^2,one(modulus))
    address=(1+elliptic/local_rect.K)/2
    remote || (address-=im*g.L[j])
    j==1 ? conj(address) : address
end

function circle_preimage(g,F,marks,z;panels=192)
    Z=auxiliary_coordinate(marks,z)
    polynomials=([-Z; F.inside[2:end]], [1; -Z-F.inside[1]; F.outside])
    for j in (1,2)
        u=disk_root(polynomials[j],panels)
        isnothing(u) || return j, rectangle_address(g,j,u)
    end
    error("unresolved chart; increase the contour quadrature or evaluate on the seam")
end

# Evaluate the local elliptic output without subtracting two long heights.
# A shift by one imaginary half-period exchanges sn and 1/(k sn).
function circle_filter_value(g,j,address)
    tile=g.blocks[j]
    raw,swapped=CW._elliptic_cell(2address-1,tile.T,tile.seed)
    if xor(swapped,isodd(g.tiles[j]))
        num,den=1-tile.delta,tile.k*raw
    else
        num,den=(1-tile.delta)*raw,one(raw)
    end
    P=tile.edge
    (P[1,1]*num+P[1,2]*den)/(P[2,1]*num+P[2,2]*den)
end

# Recover the disk map in each chart at a complex rectangular address, then
# compare the resulting physical z against a separately computed degree-n R.
function verify_block_value(g,F,marks,j,reference)
    distance=0.25
    d=complex(0.385,j==1 ? -distance : distance) # relative to the seam
    x=sphere_x(d,g.L[j])/(j==1 ? g.a : 1.)
    t=1-2x
    small=inv(t+sqrt(t-1)*sqrt(t+1))
    @assert abs(small)<1
    Z=j==1 ? inner(F,small) : outer(F,inv(small))
    z=physical_input(Z,marks)
    tile=g.blocks[j]
    w=(1-tile.delta)*CW.elliptic_value(2d-1,tile.T)
    P=tile.edge
    y=(P[1,1]*w+P[1,2])/(P[2,1]*w+P[2,2])
    found,address=circle_preimage(g,F,marks,z)
    expected=d+(j==1 ? im : -im)*g.L[j]
    @assert found==j && abs(address-expected)<1e-11
    @assert abs(circle_filter_value(g,found,address)-y)<1e-11
    error=abs(CircleContactReference.explicit_value(reference,z)-y)
    @printf("    block=%d  |R_contact(z)-y|=%.3g\n",j,error)
    @assert imag(z)>0 && error<2e-10
end

function verify_circle_welding(n,m,p=40,N=251)
    g=circle_geometry(n,m)
    F=circle_maps(g,p,N)
    marks=physical_marks(g,F)
    # The validation grid is shifted and disjoint from the fitting grid.
    angles=2π .* (((0:2N).+0.37)./(2N+1).-0.5)
    residual=maximum(abs(inner(F,cis(g.gamma(t)))-outer(F,cis(t))) for t in angles)
    old=CW.welded_threebands(n,m,0.1;second_weight=1.,third_weight=0.5,order=36)
    log_ratio=abs(log(marks.k/CW._weld_outer(old.modulus).q))
    @printf("n=%d m=%d p=%d nodes=%d  weld residual=%.3g  |log(k/k_ref)|=%.3g\n",
            n,m,p,N,residual,log_ratio)
    @assert residual<1e-10 && log_ratio<2e-9
    if n-m>=10
        # A fixed physical point also checks the remote-edge asymptotic formula.
        z=complex(big"-0.3",big"0.9")
        block,address=circle_preimage(g,F,marks,z)
        limiting=acos(-1/z)/big(π)
        @printf("    z=-0.3+0.9i  block=%d  |Phi_2-limit|=%.3g\n",block,abs(address-limiting))
        @assert block==2 && abs(address-limiting)<1e-4
    end
    if n<=20
        reference=CircleContactReference.explicit_weighted(n,m;epsilon=0.1)
        for j in (1,2)
            verify_block_value(g,F,marks,j,reference)
        end
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    if isempty(ARGS)
        for (n,m) in ((4,2),(20,10),(1000,500),(1_000_000,500_000),(1000,1),(1000,999))
            verify_circle_welding(n,m)
        end
    elseif length(ARGS)==4
        n,m=parse.(Int,ARGS[1:2])
        z=complex(parse.(BigFloat,ARGS[3:4])...)
        imag(z)>0 || throw(ArgumentError("expected a point in the open upper half-plane"))
        g=circle_geometry(n,m)
        F=circle_maps(g,40,251)
        j,address=circle_preimage(g,F,physical_marks(g,F),z)
        println("block = ",j,"   zeta = ",ComplexF64(address))
        println("R(z) = ",ComplexF64(circle_filter_value(g,j,address)))
    else
        error("usage: verify_circle_welding.jl [n tiles_in_block_1 real_z imag_z]")
    end
end
