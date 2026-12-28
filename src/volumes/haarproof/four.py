"""Mellin integration for degree four on a real alphabet over Q.

The six irreducible denominators produce nine real forms. Endpoint
coefficients are represented by polynomials modulo rho^2 + 2 rho - 1.
"""

from collections import defaultdict
from functools import lru_cache

from flint import fmpq as Q, fmpq_poly as P
from . import formula, mellin
from .formula import Rat, one
from .mellin import x
from .words import shuffle, product_words, UNIT

RHO = x**2 + 2 * x - 1
DEN = (x, x - 1, x + 1, 1 + x**2, RHO, x**2 - 2 * x - 1)
FORMS = tuple((x**j, p) for p in DEN for j in range(p.degree()))
BASIS = tuple(Rat(a, b) for a, b in FORMS)
OFFSETS = (0, 1, 2, 3, 5, 7)


def factors(p):
    for f, m in p.factor()[1]:
        yield DEN.index(f / f.leading_coefficient()), m


def dlog(t):
    d = defaultdict(int)
    for p, s in ((t.a, 1), (t.b, -1)):
        for i, k in factors(p):
            for j, c in enumerate(DEN[i].derivative().coeffs()):
                d[OFFSETS[i] + j] += s * k * int(c)
    return {i: k for i, k in d.items() if k}


def logarithm(t):
    # Constants at rho and functions at variable t are separate words.
    h = {((), (a,)): Q(k) for a, k in dlog(t).items()}
    leading = lambda p: next(c for c in p.coeffs() if c)
    v = leading(t.a) / leading(t.b)
    assert v > 0
    e = 0
    while v < 1:
        v *= 2
        e -= 1
    while v > 1:
        v /= 2
        e += 1
    assert v == 1
    if e:
        h[(2,), ()] = Q(2 * e)  # log 2 = 2 log(1+rho)
    return h


def prefix(w, a):
    return {(b, (i,) + u): v * c for (b, u), v in w.items() for i, c in a.items()}


@lru_cache(None)
def zeta(j):
    # Pull back Li_j(z) from 0 to 1 via z=2t/(1-t^2).
    assert j in (2, 3)
    z = Rat(2 * x, 1 - x * x)
    w = {k: -v for k, v in logarithm(1 - z).items()}
    for _ in range(j - 1):
        w = prefix(w, dlog(z))
    assert all(not b for b, u in w)
    return {(u, ()): v for (b, u), v in w.items()}


def classical(t, j):
    if j == 0:
        return UNIT
    if j == 1:
        return {k: -v for k, v in logarithm(1 - t).items()}
    assert t(0) in (0, 1)
    w = prefix(classical(t, j - 1), dlog(t))
    if t(0) == 1:
        w.update(zeta(j))
    return w


def expand(a, reduced):
    h = defaultdict(Rat)
    for (i, j, pi, log, m), p in reduced.items():
        t = Rat(a[i], a[j])
        g = classical(t, m)
        if log:
            g = product_words(g, logarithm(t))
        if pi:
            g = product_words(g, {k: 6 * v for k, v in zeta(2).items()})
        for w, c in g.items():
            h[w] += p * c
    return {w: c for w, c in h.items() if c}


def split(R):
    """Hermite reduction R = U' + sum v_i BASIS_i over Q."""
    pol, rem = divmod(R.a, R.b)
    U = Rat(pol.integral())
    v = {}
    for i, m in factors(R.b):
        f = DEN[i]
        fm = f**m
        # Extract the entire polar part B/f^m at once by modular inversion.
        g, inv, _ = (R.b // fm).xgcd(fm)
        assert g == one
        B = ((rem % fm) * inv) % fm
        g, inv, _ = f.derivative().xgcd(f)
        assert g == one
        for k in range(m - 1, 0, -1):
            C = -((B % f) * inv % f) / k
            # B/f^(k+1) = (C/f^k)' + Bnew/f^k
            B = (B + k * C * f.derivative()) // f - C.derivative()
            if C:
                U += Rat(C, f**k)
        assert B.degree() < f.degree()
        for j, c in enumerate(B.coeffs()):
            if c:
                v[OFFSETS[i] + j] = c
    return U, v


def primitive(h):
    left = defaultdict(Rat, h)
    out = defaultdict(Rat)
    for n in range(3, -1, -1):
        for a, w in list(left.keys()):
            if len(w) != n:
                continue
            R = left.pop((a, w))
            if not R:
                continue
            U, v = split(R)
            out[a, w] += U
            if w:
                left[a, w[1:]] -= U * BASIS[w[0]]
            for b, c in v.items():
                out[a, (b,) + w] += Rat(c)
    assert not left
    return {k: y for k, y in out.items() if y}


def derivative(h):
    z = defaultdict(Rat)
    for (a, w), u in h.items():
        z[a, w] += Rat(u.a.derivative() * u.b - u.a * u.b.derivative(), u.b**2)
        if w:
            z[a, w[1:]] += u * BASIS[w[0]]
    return {k: y for k, y in z.items() if y}


@lru_cache(None)
def translate(c, upper):
    """Coefficients of p(r+h), in Q[r]/(r^2+2r-1) or at r=0."""
    if not upper:
        return tuple(P(v) for v in c)
    g = []
    for v in reversed(c):
        g = (
            [P(v) + (x * g[0]) % RHO if g else P(v)]
            + [g[j - 1] + (x * g[j]) % RHO for j in range(1, len(g))]
            + (g[-1:] if g else [])
        )
    return tuple(g)


def laurent(R, upper, top):
    num = translate(tuple(R.a.coeffs()), upper)
    den = translate(tuple(R.b.coeffs()), upper)
    m = next(j for j, c in enumerate(den) if c)
    den = den[m:]
    g, inv, _ = den[0].xgcd(RHO)
    assert g == one
    c = {}
    for j in range(m + top + 1):
        v = num[j] if j < len(num) else P()
        for k in range(1, min(len(den), j + 1)):
            v -= den[k] * c[j - k - m]
        c[j - m] = (v * inv) % RHO
    return c


@lru_cache(None)
def kernel(i, upper, n):
    return laurent(BASIS[i], upper, n - 1)


@lru_cache(None)
def series(w, upper, N):
    """Terms h^j log|h|^k times the regularized endpoint word v."""
    if not w:
        return {(0, 0, ()): one}
    ans = defaultdict(P)
    if upper:
        ans[0, 0, w] = one
    f = kernel(w[0], upper, N)
    for (j, k, v), c in series(w[1:], upper, N).items():
        for i, d in f.items():
            l = i + j + 1
            if l > N or not d:
                continue
            a = (c * d) % RHO
            if l == 0:
                ans[0, k + 1, v] += a / (k + 1)
            else:
                for s in range(k, -1, -1):
                    a /= l
                    ans[l, s, v] += a
                    a *= -s
    return {k: v for k, v in ans.items() if v}


def endpoint(h, upper):
    value = defaultdict(P)
    for (a, w), R in h.items():
        c = laurent(R, upper, 0)
        for (j, k, u), d in series(w, upper, -min(c)).items():
            if k:
                continue
            for z in shuffle(a, u):
                value[z] += (d * c[-j]) % RHO
    return {w: c for w, c in value.items() if c}


def integrate(h, verify=True):
    U = primitive(h)
    if verify:
        v = derivative(U)
        assert v.keys() == h.keys() and all(not (v[k] - h[k]) for k in h)
    upper = endpoint(U, True)
    lower = endpoint(U, False)
    values = {
        k: upper.get(k, P()) - lower.get(k, P()) for k in upper.keys() | lower.keys()
    }
    return {k: v for k, v in values.items() if v}


def full_cell(case, verbose=False):
    data = mellin.calc(case, verbose)
    return integrate(expand(data[0], formula.reduce_result(data)))


def combine(outer, inner):
    vals = {
        w: 2 * (outer.get(w, P()) + inner.get(w, P()))
        for w in outer.keys() | inner.keys()
    }
    return {w: (c[0] - c[1], c[1]) for w, c in vals.items() if c}
