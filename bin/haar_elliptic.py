"""Exact reduction of SU(6) genus-one Haar asymptotic coefficients.

Run with Python >= 3.10 and python-flint 0.9.0. The optional quadrature
(--numeric) also needs mpmath. The certificate uses rational arithmetic.
See volumes-haar-elliptic.md for the recurrence and notation.
"""

import argparse
from functools import lru_cache as memo
from itertools import combinations
from math import comb, factorial

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx
from flint import fmpq_poly as P

R = fmpq_mpoly_ctx.get(("u", "x"))
u, x = R.gens()
roots = [0 * u, u, 1 + 0 * u, x]
pairs = list(combinations(range(4), 2))


def choose(i, k):
    return comb(i + k - 1, k) * (-1) ** k


@memo(None)
def cnumer(i, j, last):
    # numerator c_{i,j+1} denominator product over l != i (roots[i]-roots[l])^(m_i+m_l-1)
    mult = [6, 6, 6, last]
    co = [1 + u * 0] + [u * 0] * (mult[i] - 1 - j)
    for l in range(4):
        if l == i:
            continue
        r = roots[i] - roots[l]
        w = [r ** (mult[i] - 1 - k) * choose(mult[l], k) for k in range(len(co))]
        co = [sum(co[k] * w[t - k] for k in range(t + 1)) for t in range(len(co))]
    return co[-1]


@memo(None)
def logcoeff(mixed):
    # common denominator (u(1-u))^11*chi^(17 or 20)
    n = 20 if mixed else 17
    H = [sum(Q(1, j) for j in range(1, i + 1)) for i in range(35)]
    out = [u * 0 for _ in range(7)]
    for k, (i, j) in enumerate(pairs):
        for lasti, lastj in [(12, 14), (14, 12)] if mixed else [(12, 12)]:
            ni, nj = [6, 6, 6, lasti], [6, 6, 6, lastj]
            remainder = 1 + u * 0
            for a, b in pairs:
                if (a, b) == (i, j):
                    continue
                d = n if b == 3 else 11
                if i in (a, b):
                    d -= ni[a] + ni[b] - 1
                if j in (a, b):
                    d -= nj[a] + nj[b] - 1
                remainder *= (roots[b] - roots[a]) ** d
            p0 = 34 + (n if j == 3 else 11) - (ni[i] + ni[j] + nj[i] + nj[j] - 2)
            for t in range(ni[i]):
                for s in range(nj[j]):
                    factor = Q(
                        (1 if mixed else 2) * factorial(34) * (-1) ** (t + i + j + n),
                        factorial(t) * factorial(s) * factorial(34 - t - s),
                    )
                    p = p0 - t - s
                    v = (
                        factor
                        * cnumer(i, t, lasti)
                        * cnumer(j, s, lastj)
                        * (roots[j] - roots[i]) ** p
                        * remainder
                    )
                    out[k + 1] += v
                    out[0] += v * (H[34] - H[34 - t - s])
    assert sum(out[1:]) == 0
    return out


a = P([0, 1])
m = 1 - a
g = a * m
rts = [P([0]), a, P([1])]


def qpoly(c):
    arr = [P([]) for _ in range(c.degrees()[1] + 1)]
    for (i, j), v in c.terms():
        arr[j][i] = v
    return arr


def divpoly(q, n):
    # divide by chi^n; chi=x(x-u)(1-x)
    tail = [P([]) for _ in range(3 * n + 1)]
    for i in range(n + 1):
        for j in range(n + 1):
            tail[n + i + j] += comb(n, i) * (-a) ** (n - i) * comb(n, j) * (-1) ** j
    t = []
    q = q[:]
    while len(q) > 3 * n:
        b = (-1) ** n * q[-1]
        t.append(b)
        for k, r in enumerate(tail):
            q[len(q) - 3 * n - 1 + k] -= b * r
        assert not q[-1]
        q.pop()
    return t[::-1], q


def add(v, w):
    return tuple(i + j for i, j in zip(v, w))


def scale(c, v):
    return tuple(i * c for i in v)


def combine(v1, v2, v3):
    return add(v1, add(v2, v3))


zero = (P([]), P([]))
o0 = (P([1]), P([0]))
o1 = (P([0]), P([1]))


def moments(ridx, tidx, n, deg):
    # for the negative powers and the polynomial part, compute moments (x-r)^i wrt dx/y
    # if tidx!=-1 compute logarithmic correction, same basis
    r = rts[ridx]
    t = rts[tidx]
    c = [-a, g, -m][ridx]
    b = 1 + a - 3 * r
    d = 1 + a - t - 2 * r
    corr = int(ridx == tidx)
    M = {0: o0, 1: add(o1, scale(-r, o0))}
    L = {0: zero, 1: ([1 + a, P([1]), a][tidx], P([-2]))}
    # M[-k],L[-k] multiplied by c^k
    for s in range(-1, -n - 1, -1):
        den = 2 * s + 1
        cw = 1 if s == -1 else c
        M[s] = scale(
            Q(1, den),
            add(scale((2 * s + 3) * cw, M[s + 2]), scale(-2 * (s + 1) * b, M[s + 1])),
        )
        L[s] = scale(
            Q(1, den),
            combine(
                scale((2 * s + 3) * cw, L[s + 2]),
                scale(-2 * (s + 1) * b, L[s + 1]),
                combine(
                    scale(2 * cw, M[s + 2]),
                    scale(-2 * d, M[s + 1]),
                    scale(-2 * corr, M[s]),
                ),
            ),
        )
    if ridx == 0:
        for s in range(deg - 2):
            den = 2 * s + 3
            M[s + 2] = scale(
                Q(1, den),
                add(scale(2 * (s + 1) * b, M[s + 1]), scale((2 * s + 1) * c, M[s])),
            )
            L[s + 2] = scale(
                Q(1, den),
                combine(
                    scale(2 * (s + 1) * b, L[s + 1]),
                    scale((2 * s + 1) * c, L[s]),
                    combine(
                        scale(-2, M[s + 2]),
                        scale(2 * d, M[s + 1]),
                        scale(2 * c * corr, M[s]),
                    ),
                ),
            )
    return M, L


def reduce(q, tidx, n):
    t, h = divpoly(qpoly(q), n)
    D = g ** (2 * n)
    Z = zero
    H = zero
    for i, r in enumerate(rts):
        c = [-a, g, -m][i]
        b = 1 + a - 3 * r
        M, L = moments(i, tidx, n, len(t))
        if i == 0:
            for j, v in enumerate(t):
                Z = add(Z, scale(v * D, M[j]))
                H = add(H, scale(v * D, L[j]))
        # expand h at x=r
        w = [
            sum(h[j] * comb(j, l) * r ** (j - l) for j in range(l, len(h)))
            for l in range(n)
        ]
        # expand (1+b*s/c-s^2/c)^(-n) multiplying at order k by c^k
        e = [
            sum(
                choose(n, k - j) * comb(k - j, j) * b ** (k - j * 2) * (-c) ** j
                for j in range(k // 2 + 1)
            )
            for k in range(n)
        ]
        factor = (g / c) ** (2 * n)
        for k in range(n):
            v = factor * sum(w[j] * e[k - j] * c**j for j in range(k + 1))
            Z = add(Z, scale(v, M[k - n]))
            H = add(H, scale(v, L[k - n]))
    return Z, H if tidx >= 0 else zero


def allcoeff(d):
    out = logcoeff(False)
    n = 11 if d == 4 else 13
    if d == 6:
        chi = x * (x - u) * (1 - x)
        z = chi.derivative(1)
        w = Q(29, 48) * chi * z.derivative(1) - Q(21, 32) * z * z
        out = [chi * w * p + 3 * q for p, q in zip(out, logcoeff(True))]

    z, h = zip(*(reduce(q, tidx, n) for q, tidx in zip(out, (-1, -1, -1, 0, -1, 1, 2))))
    assert not any(sum(w[i] for w in z[1:]) for i in range(2))
    assert add(z[5], z[6]) == zero  # both unknown logarithmic periods vanish
    eq = [
        tuple(z[0][i] + sum(w[i] for w in h) for i in range(2)),
        add(z[1], scale(Q(1, 2), add(z[3], z[5]))),
        z[4],
    ]
    return [j for i in eq for j in i]


def fourth_or_sixth_power(d):
    # The entries are numerator polynomials for the K and E terms in
    # the constant, log(u) and log(1-u) parts, in that order.
    terms = allcoeff(d)
    n = 11 if d == 4 else 13
    p = [v / g ** (2 * n) for v in terms]
    # Check that all endpoint expansions start at least two orders
    # after the denominator g**9. This justifies integration by parts.
    neglog = sum(Q(1, j) * a**j for j in range(1, 12))
    for j in (0, 1):
        U, V, W = p[j::2]
        assert not V.truncate(11) and not W(m).truncate(11)
        assert not (U - W * neglog).truncate(11)
        assert not (U(m) - V(m) * neglog).truncate(11)

    def derivative(v):
        return g * v.derivative() - 8 * (1 - 2 * a) * v

    q = [p[i] + a * p[i + 1] + Q(2, d) * derivative(p[i + 1]) for i in [0, 2, 4]]
    q[0] += Q(2, d) * (m * p[3] - a * p[5])
    sg = (-1) ** (d // 2)
    assert q[0](m) == sg * q[0] and q[2] == sg * q[1](m)
    return q


def op(d, f, h=0):
    # f log(x) + h, only
    def step(v, k):
        fv, hv = v
        return (
            g * fv.derivative() + (k - d // 2) * m * fv - 8 * g.derivative() * fv,
            g * hv.derivative()
            + (k - d // 2) * m * hv
            - 8 * g.derivative() * hv
            + m * fv,
        )

    b = [zero for j in range(d + 2)]
    b[d] = (f, h * P([1]))
    for j in range(d, 0, -1):
        b[j - 1] = scale(
            Q(-2, d + 1 - j), add(step(b[j], j), scale(-Q(j + 1, 2) * m, b[j + 1]))
        )
    return add(step(b[0], 0), scale(-Q(1, 2) * m, b[1])), b[: d + 1]


def eliminate(d, p):
    v = p
    F = P([])
    for j in range(8):
        f = a**j * m**8
        u = op(d, f)[0][0]
        if v[j]:
            c = v[j] / u[j]
            F += c * f
            v -= c * u
        f = m**j * a**8
        u = op(d, f)[0][0]
        if v(m)[j]:
            c = v(m)[j] / u(m)[j]
            F += c * f
            v -= c * u
    while v.degree() >= 17 + d:
        f = a ** (v.degree() - 17 - d) * g**8
        u = op(d, f)[0][0]
        assert u.degree() == v.degree(), (u.degree(), v.degree())
        c = v.leading_coefficient() / u.leading_coefficient()
        F += c * f
        v -= c * u
    assert v == p - op(d, F)[0][0]
    return F, v / g**8


def reduce_to_moments(d):
    sg = (-1) ** (d // 2)
    q = fourth_or_sixth_power(d)
    f, _ = eliminate(d, q[1])
    f -= f[8] * g**8
    R = (q[1] - op(d, f)[0][0]) / g**8
    U = op(d, f)[0][1]
    h, S = eliminate(d, q[0] - U - sg * U(m))

    # Verify both the log(1-u) term and the reflected derivative.
    def reflected_op(f):
        v, w = op(d, f(m))[0]
        return (-v(m), -w(m))

    assert q[2] - sg * R(m) * g**8 == reflected_op(-sg * f(m))[0]
    assert q[0] - S * g**8 == op(d, h)[0][0] + U + reflected_op(-sg * f(m))[1]
    F = h + sg * f(m) * sum(a**j * Q(1, j) for j in range(1, 10))
    D = -sg * F[8]
    assert not F.truncate(8)
    assert not f.truncate(9)
    assert h + sg * h(m) == 0
    return S / g, R / a, D


def expected(d):
    if d == 4:
        A = Q(7508286936800897557, 285312496435200)
        B = Q(1954311344605812631, 142656248217600)
        C = Q(10853009937, 8388608)
        return A - B * g, C * (1 - g), -Q(3, 4) * B
    assert d == 6
    alpha = -Q(439386877893964286436107, 7443337753154027520)
    beta = -Q(763618611959271163404253, 11165006629731041280)
    gamma = Q(284527172634201386385230029, 1240556292192337920)
    S = alpha * (1 - 2 * a) * (1 - Q(47, 2) * g)
    R = (
        beta * (1 - a) * (1 - a / 2)
        + gamma * (a - 2) * a**2
        + alpha / 3 * P([0, -256, -20240, 0, 19529, -15053, 4374])
    )
    return S, R, -35 * alpha


def numeric(d, coefficients):
    from mpmath import mp

    mp.dps = 75
    S, R, D = coefficients

    def coeffs(p):
        return [mp.mpf(str(a)) for a in p.coeffs()[::-1]]

    s, r, D = coeffs(S), coeffs(R), mp.mpf(str(D))
    sg = (-1) ** (d // 2)

    def f(t):
        m = 1 - t
        K = mp.ellipk(t)
        K2 = mp.pi / 2 / mp.agm(1, mp.sqrt(t))
        w = (
            mp.polyval(s, t)
            + mp.polyval(r, t) * mp.log(t) / m
            + sg * mp.polyval(r, m) * mp.log1p(-t) / t
        )
        return (K**d + sg * K2**d) * w

    return (mp.quad(f, [0, mp.mpf(".5")]) + D) / mp.pi**4 / (72 if d == 4 else 45)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all exact checks are enabled.")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument(
        "--numeric",
        action="store_true",
        help="also evaluate the final quadratures with mpmath",
    )
    run = args.parse_args()
    for d, name in ((4, "C1"), (6, "D1")):
        result = reduce_to_moments(d)
        assert result == expected(d)
        print(name, "exact identities verified")
        if run.numeric:
            print(name, numeric(d, result))
