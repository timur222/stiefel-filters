# Gauss-Legendre on [-1,1] with weights normalized to sum to one.
function gauss(n)
    q = eigen(SymTridiagonal(zeros(n),[k/sqrt(4k^2-1) for k=1:n-1]))
    [(q.values[i],q.vectors[1,i]^2) for i in 1:n]
end
const INNER_RULE = gauss(17)

# Each triple stores a scalar and the partial derivatives in y and z.
# The length is exp(pref/3) times the integral over the real line of
# exp(2v/3) / cbrt(prod(exp(v)+exp(r[k]))). Differentiate the integrand
# before translating v and scaling its height for numerical stability.
# Return the log length and its two derivatives.
function log_length(pref,r)
    rs = first.(r)
    rm = (minimum(rs)+maximum(rs))/2
    rr = rs .- rm
    t = sort(collect(rr))
    lo,hi = t[1]-55,t[4]+55
    n = ceil(Int,(hi-lo)/5)
    width = (hi-lo)/n
    f = fy = fz = 0.
    for j in 1:n
        mid = lo+(j-.5)*width
        for (node,w) in INNER_RULE
            v = mid+node*width/2
            e = exp.(-1 .* abs.(rr .- v))
            s = max(t[1]-v,0.)+max(t[2]-v,0.)+max(v-t[3],0.)+max(v-t[4],0.)
            g = w*exp(-s/3)/cbrt(prod(1 .+ e))
            sy = sz = 0.
            for k in 1:4
                sigma = (v<=rr[k] ? 1. : e[k])/(1+e[k])
                sy += sigma*r[k][2]
                sz += sigma*r[k][3]
            end
            f += g
            fy += sy*g
            fz += sz*g
        end
    end
    (log(f*width)+(pref[1]-2rm-t[3]-t[4])/3, (pref[2]-fy/f)/3,(pref[3]-fz/f)/3)
end

# Each xij holds log(e_j - e_i) and its two partial derivatives.
# Return the Klein coordinates and their gradients on a surface.
function klein_distances(x12,x13,x14,x15,x23,x24,x25,x34,x35,x45)
    l2 = log_length(x23.-x12.-x24.-x25, (x15,x13.-x12,x34.-x24,x35.-x25))
    l3 = log_length(x34.-x13.-x23.-x35, (x15,x14.-x13,x24.-x23,x45.-x35))
    l4 = log_length(x45.-x14.-x24.-x34, (x15,x15.-x14,x25.-x24,x35.-x34))
    l6 = log_length(x15.-x12.-x13.-x14, (x15,x15.-x12,x15.-x13,x15.-x14))
    c = log(1+exp(l2[1]-l3[1])+exp(l4[1]-l3[1]))+l3[1]
    u,v,w = exp(l2[1]-c),exp(l4[1]-c),exp(l6[1]-c)
    d = u.*l2 .+ v.*l4 .+ (1-u-v).*l3
    return (u,v,w), (u*(l2[2]-d[2]),u*(l2[3]-d[3])),
           (v*(l4[2]-d[2]),v*(l4[3]-d[3])), (w*(l6[2]-d[2]),w*(l6[3]-d[3]))
end
