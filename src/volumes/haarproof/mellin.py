"""Exact Mellin reduction for three-band Haar probabilities. Python with python-flint."""

from collections import defaultdict
from math import comb
from flint import fmpq as Q, fmpq_poly as P
from itertools import product, permutations

x = P([0, 1])


def mul(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        if c:
            for j, d in enumerate(b):
                if d:
                    v[i + j] += c * d
    return v


def H(k):
    # Coefficients of z^p w^(k-p) in H_0 + L H_1.
    h = [defaultdict(Q), defaultdict(Q)]
    for b in range(1, 7):
        for d in range(min(k, 6 - b) + 1):
            u = 6 - b - d
            t = Q(comb(k, d) * (-1) ** u * comb(5 + u, 5))
            for v in range(6 - u):
                p = k - d + 1 - b + v
                c = t * comb(5 - u, v) * (-1) ** (5 - u - v)
                if b == 1:
                    h[1][p] -= c
                else:
                    c *= Q((-1) ** (b - 1), b - 1)
                    h[0][p] += c
                    h[0][k - p] -= c
    return [(p, j, c) for j in range(2) for p, c in h[j].items() if c]


def polynomial(a, ring=P):
    w = [ring([1])]
    for t in a:
        w = mul(w, [t * t, 2 * t, 1])
    h = [H(k) for k in range(len(w) + 2)]
    g = defaultdict(ring)
    for i in range(len(w)):
        for j in range(i, len(w)):
            h0 = defaultdict(Q)
            for u, v, sgn in ((i, j + 2, 1), (i + 1, j + 1, -2), (i + 2, j, 1)):
                for p, l, c in h[u]:
                    for q, m, d in h[v]:
                        h0[p + q, l + m] += sgn * c * d
            y = w[i] * w[j] / (2 if i == j else 1)
            for (p, l), c in h0.items():
                if c:
                    g[i + j + 2, p, l] += y * c
    out = defaultdict(ring)
    for (d, p, l), c in g.items():
        for k in range(13):
            u, v = p + k + 1, d - p + 13 - k
            out[u, v, l] += c * (comb(12, k) * (-1) ** (k + u + v))
    # Coefficients here include the signs (-1)^(p+q) in the Mellin product.
    if ring is P:
        for (p, q, j), c in out.items():
            assert out[q, p, j] == (-1) ** j * c
    return {k: v for k, v in out.items() if v}


def anchors(case):
    if case == "2":
        return [x, x * (1 + x), 1 + x]
    if case == "3r":
        # ell = x(2+x)/(1+2x), h=1.
        # (ell-A)/(1-A)=x(2+x)/(1+x)^2.
        return [
            x * (2 + x) * (1 + 2 * x),
            x * (2 + x) * (1 + x) ** 2,
            (1 + 2 * x) * (1 + x) ** 2,
        ]
    if case == "3m":
        # ell=x^2, h=x(2+x)/(1+2x)
        # ell/h=x(1+2x)/(2+x), (ell-A)/(h-A)=x/(2+x), (1-ell)/(1-h)=1+2x
        return [x, x * (1 + 2 * x), 2 + x, (1 + 2 * x) * (2 + x)]
    if case == "4r":
        u = (1 - x) * (1 + x) ** 3
        v = (1 + x**2) * (1 + 2 * x - x**2)
        return [4 * x * u, 4 * x * v, u * v]
    if case == "4m":
        u, v = 1 + x**2, 1 + 2 * x - x**2
        return [x * (1 - x) * v, x * (1 + x) * u, (1 - x) * u, (1 + x) * v]
    raise ValueError(case)


def jac(a):
    rows = [[1, t, *([t**2] if len(a) == 4 else []), t.derivative()] for t in a]
    r = P()
    for perm in permutations(range(len(a))):
        inv = sum(k > l for i, k in enumerate(perm) for l in perm[i + 1 :])
        t = 1
        for i, k in enumerate(perm):
            t = t * rows[i][k]
        r += (-1) ** inv * t
    return r if r(Q(1, 2)) > 0 else -r


def weights(a, i, pmin, ring=P):
    t = a[i]
    # One common polynomial denominator for all t^p W_t(p+s).
    den = t ** (6 - pmin)
    v = [ring([1])]
    for j, u in enumerate(a):
        if j == i:
            continue
        d = u - t
        den *= d**11
        v = mul(v, [(-1) ** k * comb(5 + k, 5) * d ** (5 - k) for k in range(6)])[:6]
    # Binomial factor binom(b-s-1,b-1) = prod_{k=1}^{b-1}(1-s/k).
    w = [ring() for _ in range(6)]
    f = [Q(1)]
    for b in range(1, 7):
        y = v[6 - b] * t ** (6 - b)
        for k, r in enumerate(f):
            w[k] += y * r
        f = mul(f, [Q(1), -Q(1, b)])

    def shift(p):
        scale = t ** (p - pmin)
        return [
            sum(c * comb(j, k) * p ** (j - k) for j, c in enumerate(w) if j >= k)
            * scale
            for k in range(6)
        ]

    return den, shift


def shift_all(a, terms):
    p0 = min(p for p, q, j in terms)
    den, fs = zip(*(weights(a, i, p0) for i in range(len(a))))
    return den, [{p: f(p) for p in set(k[0] for k in terms)} for f in fs]


def residues(a, terms, ws, i, j):
    # Polynomial F_l(s) and finite contour corrections, grouped by the integer m.
    L = 6 * len(a)
    F = [[P() for _ in range(11)] for _ in range(3)]
    correction = defaultdict(P)
    for p, q in sorted(set(k[:2] for k in terms)):
        top = max(-p, q - L)
        assert p + q > 0 and p + q < 2 * L
        if i >= j and top < 0:
            continue
        z = mul(ws[i][p], [(-1) ** k * c for k, c in enumerate(ws[j][q])])
        for ell in range(3):
            c = terms.get((p, q, ell))
            if not c:
                continue
            if i < j:
                for k, v in enumerate(z):
                    F[ell][k] += c * v
            if top < 0:
                continue
            # m=0, averaged between contours ±1/2, plus its reflection.
            if ell == 0:
                correction[0, 0, 0] -= c * z[1]
                correction[0, 0, 1] -= c * z[0]
            if ell == 1:
                correction[0, 1, 0] += c * z[0] * Q(2, 3)
            if ell == 2:
                correction[0, 1, 0] += c * z[1] * Q(4, 3)
                correction[0, 1, 1] += c * z[0] * Q(4, 3)
        for m in range(1, top + 1):
            v = sum(y * m**k for k, y in enumerate(z))
            d = sum(k * y * m ** (k - 1) for k, y in enumerate(z) if k)
            f0, f1, f2 = (terms.get((p, q, k), 0) for k in range(3))
            correction[m, 0, 0] += 2 * (
                (-v * f0 + d * f1) / m
                + (2 * d * f2 - 2 * v * f1) / (m * m)
                - 6 * v * f2 / (m**3)
            )
            correction[m, 0, 1] += 2 * v * (f1 * m + 2 * f2) / (m * m)
    polylog = defaultdict(P)
    if i < j:
        v, u, t = F
        correction[0, 0, 0] += v[1]
        correction[0, 0, 1] += v[0]
        correction[0, 1, 0] -= (2 * u[0] + 4 * t[1]) / 3
        correction[0, 1, 1] -= 4 * t[0] / 3
        for k in range(len(v)):
            polylog[1 - k, 0] += 2 * v[k]
            polylog[2 - k, 0] += (4 - 2 * k) * u[k]
            polylog[1 - k, 1] -= 2 * u[k]
            polylog[3 - k, 0] += (12 - 4 * k) * t[k]
            polylog[2 - k, 1] -= 4 * t[k]
    return (
        {k: c for k, c in correction.items() if c},
        {k: c for k, c in polylog.items() if c},
    )


def prefactor(a):
    v = jac(a)
    for i, t in enumerate(a):
        for u in a[i + 1 :]:
            v *= (t - u) ** 2
    return -v / 96


def calc(case, verbose=False):
    import time

    start = time.monotonic()
    a = anchors(case)
    terms = polynomial(a)
    den, ws = shift_all(a, terms)
    if verbose:
        print(case, "anchors", a, "J", jac(a).factor(), flush=True)
    data = {}
    for i, j in product(range(len(a)), repeat=2):
        data[i, j] = residues(a, terms, ws, i, j)
        if verbose:
            print(
                i,
                j,
                [len(t) for t in data[i, j]],
                round(time.monotonic() - start, 2),
                flush=True,
            )
    return a, den, data
