"""Exact change of basis at weight ≤4 for P1(3)."""
from math import factorial

from collections import defaultdict
from itertools import product
from functools import lru_cache
from flint import fmpq as Q
from .maps import generate, S as letters
from . import level2
from .words import shuffle, factors
from .mellin import x as x_poly


def symbol(x):
    # The integer -3 labels the sole nonintegral letter -1/2.
    if 2 * x == -1:
        return -3
    assert x == int(x)
    return int(x)


S = tuple(symbol(x) for x in letters)


def lin(*pairs):
    y = defaultdict(Q)
    for c, r in pairs:
        for i, v in r.items():
            y[i] += v * c
    return {i: v for i, v in y.items() if v}


def prod2(u, v):
    y = defaultdict(Q)
    for i, c in u.items():
        for j, d in v.items():
            e = c * d
            for z in shuffle(i, j):
                y[z] += e
    return {i: v for i, v in y.items() if v}


def prod(*args):
    v = {(): Q(1)}
    for t in args:
        v = prod2(v, t)
    return v


def unit(*w):
    return {w: Q(1)}


def exactlog(c):
    c = Q(abs(c))
    out = {}
    for p, a in ((2, -1), (3, -3)):
        k = 0
        while c.p % p == 0:
            c /= p
            k += 1
        while c.q % p == 0:
            c *= p
            k -= 1
        if k:
            out[(a,)] = Q(k)
    assert c == 1, c
    return out


def pull_phi(phi, w):
    out = unit()
    for b in w:
        out = {u + (d,): t * e for u, t in out.items() for d, e in phi[b].items()}
    return out


def dlog(f):
    v = defaultdict(Q)
    for a, c in factors(f.a):
        v[a] += c
    for a, c in factors(f.b):
        v[a] -= c
    return {symbol(a): t for a, t in v.items() if t}


def cend(f, e):
    y = f(e)
    if y not in (0, 1):
        return {}
    h = f - y
    v = next(x for x in h.a(x_poly + e).coeffs() if x) / h.b(e)
    return exactlog(v)


def expr_map(f):
    phi = (dlog(f), dlog(1 - f))
    s, t = f(0), f(1)
    u, v = cend(f, 0), cend(f, 1)

    # Transport from s to t in unit tangents, remove log slopes.
    @lru_cache(None)
    def curve(w):
        ret = []
        for i in range(len(w) + 1):
            if any(z != t for z in w[:i]):
                break
            for j in range(len(w) - i + 1):
                if any(z != s for z in w[len(w) - j :]):
                    break
                p = prod(*([v] * i + [u] * j), pull_phi(phi, w[i : len(w) - j]))
                ret.append((Q((-1) ** i, factorial(i) * factorial(j)), p))
        return lin(*ret)

    return curve


def transport(q, p):
    return lru_cache(None)(
        lambda w: lin(*[(1, prod(q(w[:i]), p(w[i:]))) for i in range(len(w) + 1)])
    )


def inverse(p):
    return lru_cache(None)(lambda w: lin(((-1) ** len(w), p(w[::-1]))))


def setup(m):
    C = [(f(0), f(1), expr_map(f)) for f in m]
    base = {Q(0): lambda w: {} if w else unit(), Q(1): lambda w: unit(*w)}
    for s, t, p in C:
        if s == 0 and t not in base:
            base[t] = p
    for s, t, p in C:
        if s == 1 and t not in base:
            base[t] = transport(p, base[Q(1)])
    return base, [(p, transport(base[t], inverse(base[s]))) for s, t, p in C]


class Solver:
    """Sparse rational elimination. The greatest remaining word is the pivot."""

    def __init__(self):
        self.piv = {}

    def reduce(self, c):
        c = {k: Q(v) for k, v in c.items() if v}
        while c:
            w = max(c)
            if w not in self.piv:
                break
            q = c[w]
            for i, z in self.piv[w].items():
                t = c.get(i, 0) - q * z
                if t:
                    c[i] = t
                elif i in c:
                    del c[i]
        return c

    def add(self, r):
        g = self.reduce(r)
        if not g:
            return 0
        q = max(g)
        self.piv[q] = {k: s / g[q] for k, s in g.items()}
        return 1

    def residual(self, c):
        d = {}
        c = self.reduce(c)
        while c:
            w = max(c)
            d[w] = c.pop(w)
            c = self.reduce(c)
        return d


def basis(base):
    """Candidate products of logs, pi^2, zeta(3) and classical polylogs."""
    L = unit(-1)
    M = unit(-3)
    p = {(0, 1): Q(-6)}
    z = {(0, 0, 1): Q(-1)}
    basics = {"l": (1, L), "m": (1, M), "p": (2, p), "Z": (3, z)}
    for k in (2, 3, 4):
        for y in (Q(1, 2), Q(1, 3), Q(2, 3), Q(1, 4), Q(3, 4), Q(1, 9), Q(8, 9)):
            if (k == 2 and y == Q(1, 2)) or (k == 3 and y == Q(1, 2)):
                continue
            t = base[y]((0,) * (k - 1) + (1,))
            basics[f"Li{k}({y})"] = (k, lin((-1, t)))
    d = defaultdict(dict)

    def recur(s, wt, t, scan):
        d[wt]["*".join(s)] = t
        for i, n in enumerate(scan):
            k, f = basics[n]
            if wt + k <= 4:
                recur(s + [n], wt + k, prod(t, f), scan[i:])

    recur([], 0, unit(), list(basics))
    return d


def lowerproducts(s, earlier, k):
    for j in range(1, k):
        for v in earlier[j].piv.values():
            for w in product(S, repeat=k - j):
                s.add(prod2(v, unit(*w)))


lev2_values = lru_cache(None)(level2.solve)


def lev2(s, k):
    v = lev2_values()
    L, p, z = unit(-1), {(0, 1): Q(-6)}, {(0, 0, 1): Q(-1)}
    a = level2.pull((0, 0, 0, 1), {0: {0: 1, -1: -1}, 1: {-1: 1}})
    for w in product((-1, 0, 1), repeat=k):
        s.add(
            lin(
                (1, unit(*w)),
                *[
                    (-h, prod(*([L] * i + [p] * j + [z] * l + [a] * m)))
                    for h, (i, j, l, m) in zip(v[w], level2.monoms[k])
                ],
            )
        )


def transformations():
    inf = None
    for rev in (False, True):
        start, end = (1, 0) if rev else (0, 1)
        h = {
            x: Q(-1) if x is inf else 1 / ((1 - x) if rev else x) - 1
            for x in letters + (inf,)
            if x != start
        }
        for pole, b0 in h.items():
            if b0 == 0:
                continue
            b = -b0
            if (rev, b) not in ((False, 3), (True, 1), (False, Q(3, 2))):
                continue
            points = {Q(0): Q(start)}
            points.update({b / (b + d): x for x, d in h.items() if x != pole})
            phi = {}
            for z, x in points.items():
                phi[z] = {} if x is inf else {symbol(x): Q(1)}
                if pole is not inf:
                    phi[z][symbol(pole)] = Q(-1)
            yield rev, phi


def indices(w):
    s = 1
    k = 1
    v = []
    for a in w:
        if a == 0:
            k += 1
        else:
            v.append((k, s / a))
            k = 1
            s = a
    assert k == 1
    return tuple(v)


def toword(ind):
    s = Q(1)
    w = ()
    for k, b in ind:
        s /= b
        w += (0,) * (k - 1) + (s,)
    return w


def extra(s, k):
    total = 0
    for rev, phi in transformations():
        T = tuple(phi)

        @lru_cache(None)
        def back(w):
            if rev:
                w = w[::-1]
            return pull_phi(phi, w)

        for j in range(1, k // 2 + 1):
            for u in product(T, repeat=j):
                if not level2.good(u):
                    continue
                for v in product(T, repeat=k - j):
                    if not level2.good(v) or (2 * j == k and v > u):
                        continue
                    # Absolute convergence without analytic continuation.
                    if u[0] == -1 or v[0] == -1 or any(abs(a) < 1 for a in u + v if a):
                        continue
                    if any(a * b not in phi for a in u if a for b in v if b):
                        continue
                    terms = [(1, prod2(back(u), back(v)))]
                    ok = True
                    for a, d in level2.stuffle(indices(u), indices(v)):
                        w = toword(a)
                        if not level2.good(w):
                            ok = False
                            break
                        terms.append((-d, back(w)))
                    if ok:
                        total += s.add(lin(*terms))
    return total


def reduce_level_three(tgt, verbose=False):
    """All endpoint reductions take place over Q. No fitted relations."""
    # Discard tuples of rational letters cached by the integration stage.
    # The elimination uses compact integer symbols with faster hashing.
    shuffle.cache_clear()
    maps = generate()
    assert len(maps) == 88
    base, curves = setup(maps)
    candidates = basis(base)
    earlier = {}
    result = {"1": tgt[()]}
    for k in range(1, 5):
        orig = {tuple(map(symbol, w)): c for w, c in tgt.items() if len(w) == k}
        s = Solver()
        lowerproducts(s, earlier, k)
        lev2(s, k)
        for curve, ref in curves:
            for w in product((0, 1), repeat=k):
                s.add(lin((1, curve(w)), (-1, ref(w))))
        assert 5**k - len(s.piv) == (2, 5, 11, 77)[k - 1]
        # Bring pivots to reduced form before the last set of identities.
        for u in sorted(s.piv):
            f = s.piv.pop(u)
            s.piv[u] = s.residual(f)
        if k == 4:
            gain = extra(s, k)
            assert gain == 52
        earlier[k] = s
        t = Solver()
        t.piv = s.piv.copy()
        kept = []
        # Label basis elements separately, below the smallest word.
        marker = -1000
        for name, f in candidates[k].items():
            if any(w[0] != marker for w in t.residual(f)):
                t.add(lin((1, f), (-1, {(marker, len(kept)): Q(1)})))
                kept.append(name)
        z = t.residual(orig)
        assert len(kept) == 5**k - len(s.piv) == (2, 5, 11, 25)[k - 1]
        assert all(w[0] == marker for w in z)
        if verbose:
            print(
                "weight",
                k,
                "rank",
                len(s.piv),
                "remaining columns",
                len(kept),
                flush=True,
            )
        for w, c in z.items():
            result[kept[w[1]]] = c
    return result
