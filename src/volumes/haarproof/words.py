"""Iterated integrals with rational letters, ordered outermost first."""

from collections import defaultdict
from functools import lru_cache
from flint import fmpq as Q
from .mellin import x
from .formula import Rat


@lru_cache(None)
def shuffle(u, v):
    if not u or not v:
        return (u + v,)
    return tuple((u[0],) + t for t in shuffle(u[1:], v)) + tuple(
        (v[0],) + t for t in shuffle(u, v[1:])
    )


def product_words(f, g):
    out = defaultdict(Q)
    for (a, b), c in f.items():
        for (u, v), d in g.items():
            for i in shuffle(a, u):
                for j in shuffle(b, v):
                    out[i, j] += c * d
    return {k: v for k, v in out.items() if v}


UNIT = {((), ()): Q(1)}
PI2 = {((0, 1), ()): Q(-6)}


def factors(p):
    for f, k in p.factor()[1]:
        assert f.degree() == 1
        yield -f[0] / f[1], k


def log_terms(t):
    d = defaultdict(int)
    for p, s in ((t.a, 1), (t.b, -1)):
        for a, k in factors(p):
            d[a] += s * k

    def leading(p):
        return next(v for v in p.coeffs() if v)

    v = abs(leading(t.a) / leading(t.b))
    e = 0
    while v < 1:
        v *= 2
        e -= 1
    while v > 1:
        v /= 2
        e += 1
    assert v == 1
    return e, {a: c for a, c in d.items() if c}


def logarithm(t):
    e, d = log_terms(t)
    h = {((), (a,)): Q(k) for a, k in d.items()}
    if e:
        h[(-1,), ()] = Q(e)
    return h


def classical(t, j):
    if j == 0:
        return UNIT
    if j == 1:
        return {w: -v for w, v in logarithm(1 - t).items()}
    assert t(0) in (0, 1)
    w = {}
    if t(0) == 1:
        w[(0,) * (j - 1) + (1,), ()] = Q(-1)
    for (b, u), v in classical(t, j - 1).items():
        for a, k in log_terms(t)[1].items():
            w[b, (a,) + u] = k * v
    return w


def expand(a, reduced):
    # First word at 1, second at variable r. G(a,w)' = G(w)/(r-a).
    h = defaultdict(Rat)
    for (i, j, pi, log, m), p in reduced.items():
        t = Rat(a[i], a[j])
        g = classical(t, m)
        if log:
            g = product_words(g, logarithm(t))
        if pi:
            g = product_words(g, PI2)
        for w, c in g.items():
            h[w] += p * c
    return {w: c for w, c in h.items() if c}


def parts(R):
    # R=polynomial + sum v[r,k]/(x-r)^k, k>0.
    pol, rem = divmod(R.a, R.b)
    terms = {}
    for a, m in factors(R.b):
        left = rem(x + a)
        right = R.b(x + a).right_shift(m)
        for j in range(m):
            c = left[0] / right[0]
            if c:
                terms[a, m - j] = c
            left = (left - c * right).right_shift(1)
    return pol, terms


def split(R):
    # R=U' + sum v[a]/(x-a).
    p, d = parts(R)
    U = Rat(p.integral())
    v = {}
    for (a, k), c in d.items():
        if k == 1:
            v[a] = c
        else:
            U += Rat(-c / (k - 1), (x - a) ** (k - 1))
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
                left[a, w[1:]] -= U / (x - w[0])
            for b, c in v.items():
                out[a, (b,) + w] += Rat(c)
    assert not left
    return {k: y for k, y in out.items() if y}


def derivative(h):
    z = defaultdict(Rat)
    for (a, w), u in h.items():
        z[a, w] += Rat(u.a.derivative() * u.b - u.a * u.b.derivative(), u.b**2)
        if w:
            z[a, w[1:]] += u / (x - w[0])
    return {k: y for k, y in z.items() if y}


@lru_cache(None)
def series(w, b, N):
    # expansion about r=b with h=r-b in powers of h and log|h|.
    # keys (exponent, log degree, constant endpoint word).
    if not w:
        return {(0, 0, ()): Q(1)}
    prev = series(w[1:], b, N)
    ans = defaultdict(Q)
    if b == 1:
        ans[0, 0, w] = Q(1)
    a = w[0]
    for (j, k, v), c in prev.items():
        if a == b:
            if j == 0:
                ans[0, k + 1, v] += c / (k + 1)
                continue
            indices = [j]
        else:
            indices = range(j + 1, N + 1)
        for l in indices:
            mult = c if a == b else c * (-1) ** (l - j - 1) / (b - a) ** (l - j)
            for s in range(k, -1, -1):
                mult /= l
                ans[l, s, v] += mult
                mult *= -s
    return {k: v for k, v in ans.items() if v}


def endpoint(h, b):
    # b rational, 0 or 1. Include the products of poles and positive powers.
    value = defaultdict(Q)
    for (a, w), R in h.items():
        p, t = parts(R)
        v = p(b)
        for (u, k), c in t.items():
            if b != u:
                v += c / (b - u) ** k
        N = max([k for u, k in t if u == b], default=0)
        for (j, k, u), c in series(w, b, N).items():
            if k:
                continue
            for z in shuffle(a, u):
                value[z] += c * (v if j == 0 else t.get((b, j), 0))
    return {k: v for k, v in value.items() if v}


def integrate(h, verify=True):
    U = primitive(h)
    if verify:
        v = derivative(U)
        assert v.keys() == h.keys() and all(not (v[k] - h[k]) for k in h)
    upper = endpoint(U, Q(1))
    lower = endpoint(U, Q(0))
    values = {k: upper.get(k, 0) - lower.get(k, 0) for k in upper.keys() | lower.keys()}
    return {k: v for k, v in values.items() if v}


def combine(items):
    g = defaultdict(Q)
    for n, v in items:
        for w, c in v.items():
            g[w] += n * c
    return {k: v for k, v in g.items() if v}
