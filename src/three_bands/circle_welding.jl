module CircleWelding

using LinearAlgebra
export circle_maps, inner, outer

"""Fourier solution of F(exp(iγ(t))) = G(exp(it)), with G(v) = v + O(1/v)."""
function circle_maps(g,p,N)
    isodd(N) && N>2p+1 || throw(ArgumentError("use an odd sample count greater than 2p+1"))
    modes=-(N÷2):(N÷2)
    t=2π .* collect(modes) ./ N
    gamma=g.gamma.(t)
    A=zeros(N,2p+1)
    target=zeros(N)
    for (row,r) in enumerate(modes)
        weight=sqrt(max(1,abs(r)))
        for j in 0:p
            # Reflection in the real axis cancels the imaginary terms.
            A[row,j+1]=weight*sum(cos.(j.*gamma.-r.*t))/N
        end
        -p<=r<0 && (A[row,p+1-r]=-weight)
        r==1 && (target[row]=weight)
    end
    coeff=A\target
    (;inside=coeff[1:p+1],outside=coeff[p+2:end])
end

# These shifted charts put the image of the interior disk centre at zero.
inner(F,u)=u*evalpoly(u,@view F.inside[2:end])
outer(F,v)=v-F.inside[1]+evalpoly(inv(v),F.outside)/v

end
