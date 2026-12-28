"""Exact cyclotomic reduction for degree four.

The real words are supplied by four.combine(). The endpoint transformation
and the proof of all relations are given in docs/volumes-haar-level8.md.
Letters 1..8 of the cyclotomic alphabet mean exp(i*j*pi/4), 0 is zero.
In a path code only, 9 denotes the point at infinity.
"""

from collections import Counter, defaultdict
from functools import lru_cache as memo
from itertools import product
from math import factorial, lcm

from flint import fmpq as Q
from flint import fmpq_poly as P
from flint import fmpz_mat, nmod_mat

A = tuple(range(9))


def idx(k):
    return (k - 1) % 8 + 1


def words(k):
    return product(A, repeat=k)


def plus(t, x, c=1):
    for a, b in x.items():
        v = t.get(a, 0) + c * b
        if v:
            t[a] = v
        elif a in t:
            del t[a]
    return t


def lin(*terms):
    out = {}
    for c, t in terms:
        if c:
            plus(out, t, c)
    return out


@memo(None)
def shuffle(u, v):
    if not u or not v:
        return (u + v,)
    return tuple((u[0],) + w for w in shuffle(u[1:], v)) + tuple(
        (v[0],) + w for w in shuffle(u, v[1:])
    )


def cfl(w):
    # Nonincreasing Lyndon factorization.
    for i in range(1, len(w)):
        u, v = w[:i], w[i:]
        if w >= v:
            yield u
            yield from cfl(v)
            return
    yield w


@memo(None)
def blocks(w):
    j = 1
    u = []
    a = 8
    for b in w:
        if b:
            u.append((j, idx(b - a)))
            j = 1
            a = b
        else:
            j += 1
    assert j == 1
    return tuple(u)


def toword(u):
    v = ()
    a = 8
    for i, b in u:
        a = idx(a + b)
        v += (0,) * (i - 1) + (a,)
    return v


def stuff(u, v):
    if not u or not v:
        yield u + v, 1
        return
    for w, c in stuff(u[1:], v):
        yield (u[0],) + w, c
    for w, c in stuff(u, v[1:]):
        yield (v[0],) + w, c
    j, a = u[0]
    h, b = v[0]
    for w, c in stuff(u[1:], v[1:]):
        yield ((j + h, idx(a + b)),) + w, -c


def good(w):
    return w[0] != 8 and w[-1] != 0


def pull(phi, w):
    out = {(): 1}
    for b in w:
        out = {u + (d,): t * e for u, t in out.items() for d, e in phi[b].items()}
    return out


def dist(k):
    p = {0: {0: 2}}
    for j in (2, 4, 6, 8):
        p[j] = {j // 2: 1, j // 2 + 4: 1}
    for w in product(p, repeat=k):
        if good(w):
            yield plus({w: 1}, pull(p, w), -1)


def dual(k):
    p = {
        0: {8: 1, 4: -1},
        8: {0: 1, 4: -1},
        4: {4: -1},
        2: {6: 1, 4: -1},
        6: {2: 1, 4: -1},
    }
    for w in product(p, repeat=k):
        if good(w):
            yield plus({w: 1}, pull(p, w[::-1]), -((-1) ** k))


def rot(w, d):
    return tuple(idx(x - d) if x else 0 for x in w)


def conjugate(w):
    return tuple(idx(-j) if j else 0 for j in w)


# Exact path tests in Q[Z]/(Z^4+1).
Z = P([0, 1])

MINPOL = Z**4 + 1
ROOT2 = Z - Z**3


def value(j):
    return Z**j % MINPOL if j else P()


def bar(x):
    return x(-(Z**3)) % MINPOL


def divide(a, b):
    g, h, _k = b.xgcd(MINPOL)
    assert g == 1
    return (a * h) % MINPOL


def evaluate(t, x):
    y = P([1])
    for j in t:
        if j != 9:
            y = (y * (x - value(j))) % MINPOL
    return y


def imag_sign(v):
    c = (-(Z**2) * (v - bar(v)) / 2) % MINPOL
    a, b = c[0], c[1]
    assert c == a + b * ROOT2
    if not b or a**2 > 2 * b**2:
        return (a > 0) - (a < 0)
    return (b > 0) - (b < 0)


def verify_path(a, c, q):
    # Imaginary numerator under t=y/(1+y)
    pol = [q]
    for group, conj in ((a, False), (c, True)):
        for j in group:
            y = value(j)
            if conj:
                y = bar(y)
            u, v = (-y, 1 - y) if j != 9 else (P([1]), P([1]))
            lead = [P()] * (len(pol) + 1)
            for i, f in enumerate(pol):
                lead[i] = (lead[i] + u * f) % MINPOL
                lead[i + 1] = (lead[i + 1] + v * f) % MINPOL
            pol = lead
    signs = {imag_sign(f) for f in pol}
    assert not {-1, 1} <= signs, (a, c, q, pol, signs)


@memo(None)
def path(code):
    t = tuple(map(int, code))
    d = len(t) // 3
    assert len(t) == 3 * d
    a, b, c = t[:d], t[d : 2 * d], t[2 * d :]
    assert not (set(a) & set(b) or set(b) & set(c) or set(a) & set(c))
    assert 0 not in c and 8 not in c
    assert (0 in a) != (8 in a)

    def ratio(u, v, g):
        if g[0] == 9:
            return P([1])
        x = value(g[0])
        return divide(evaluate(u, x), evaluate(v, x))

    q, q1 = ratio(c, a, b), ratio(c, b, a)
    for n in range(d + 1):
        x = P([n])
        assert (q * evaluate(a, x) + q1 * evaluate(b, x) - evaluate(c, x)) % MINPOL == 0
    verify_path(a, c, q)
    s = 1 if 0 in a else -1
    x = P([int(s == 1)])
    endpoint = divide(q * evaluate(a, x), evaluate(c, x))
    assert endpoint != 0

    def dlog(group):
        h = Counter(group)
        h.subtract(c)
        return {k: v for k, v in h.items() if k != 9 and v}

    return s, {0: dlog(a), 8: dlog(b)}, endpoint


# Primitive additional relations. Each pair of paths agrees on the
# indicated binary words 0^j 8^(k-j), with j in the given string.
RELATIONS = {
    2: "032619 041 1",
    3: """
019 025 1
876 039 1
032619 041 12
053719 061 12
""",
    4: """
019 025 12
876 039 12
883766 042 1
032619 041 123
061549 024 3
012639 043 123
072659 045 3
053719 061 123
031579 027 23
783655 032 123
384522 016 13
182634 039 13
074819 081 2
019447366 092433 3
""",
}
# Evaluate Li_k at the endpoint of each path, using its real part or i
# times its imaginary part. Three additional words suffice at weight 4.
REAL = {
    2: ("091423",),
    3: ("089", "091423", "091726", "091322"),
    4: ("849", "091423", "091726", "091322", "092433", "093544", "091533"),
}
IMAG = {
    2: ("069", "079"),
    3: ("829", "054", "065", "043"),
    4: ("069", "079", "829", "054", "065", "043", "032", "839"),
}
# The labels below are the only ones that survive in the answer.
ARG = {
    "091423": ("a", ROOT2 - 1),
    "091726": ("b", ROOT2 / 2),
    "091322": ("c", 1 - ROOT2 / 2),
    "092433": ("d", 3 - 2 * ROOT2),
    "093544": ("e", (2 - ROOT2) / 4),
    "091533": ("f", 2 - ROOT2),
    "849": ("1/2", P([Q(1, 2)])),
}


def pulled(code, w):
    s, phi, _ = path(code)
    assert w[-1] == 8 and w[0] == 0
    return {u: c * s ** len(w) for u, c in pull(phi, w[::s]).items()}


def label(k, code):
    endpoint = path(code)[2]
    if code in ARG:
        name, x = ARG[code]
        assert endpoint == x
        return f"Li{k}({name})"
    if k == 3 and code == "089":
        assert endpoint == 1
        return "Z"
    if k == 2 and code == "069":
        assert endpoint == Z**2
        return "G"
    return f"other{k}_{code}"


def nonstandard(k):
    for line in RELATIONS[k].strip().splitlines():
        p, q, js = line.split()
        assert path(p)[2] == path(q)[2]
        for j in map(int, js):
            w = (0,) * j + (8,) * (k - j)
            yield plus(pulled(p, w), pulled(q, w), -1), {}


def projected(u, sign):
    v = {conjugate(w): c for w, c in u.items()}
    return lin((Q(1, 2), u), (Q(sign, 2), v))


def constants(k, signs):
    for sign, group in ((1, REAL[k]), (-1, IMAG[k])):
        for code in group:
            name = label(k, code)
            signs[name] = sign
            u = pulled(code, (0,) * (k - 1) + (8,))
            yield projected(u, sign), monom(-1, name)
    if k == 4:
        for sign, w in [(1, (0, 0, 1, 2)), (-1, (0, 1, 1, 3)), (-1, (0, 1, 2, 5))]:
            name = "other4_G" + "".join(map(str, w))
            signs[name] = sign
            yield projected({w: 1}, sign), monom(1, name)


# Products in the polynomial algebra of named constants. In the
# working basis, the symbols pi and G represent i*pi and i*Catalan.
def monom(c=1, *w):
    return {tuple(sorted(w)): Q(c)} if c else {}


def mul(u, v):
    ret = defaultdict(Q)
    for i, c in u.items():
        for j, d in v.items():
            ret[tuple(sorted(i + j))] += c * d
    return {k: x for k, x in ret.items() if x}


def power(u, k):
    t = monom(1)
    for _ in range(k):
        t = mul(t, u)
    return t


def initial():
    out = {(): monom(), (0,): {}, (8,): {}}
    for j in range(1, 8):
        r = min(j, 8 - j)
        l = {1: Q(1, 4), 2: Q(1, 2), 3: Q(1, 4), 4: Q(1)}[r]
        m = {1: Q(-1, 2), 2: Q(0), 3: Q(1, 2), 4: Q(0)}[r]
        out[j,] = plus(plus(monom(l, "l"), monom(m, "h")), monom(Q(4 - j, 8), "pi"))
    return out


def buildfull(k, old):
    tab = {}
    piv = []
    for w in words(k):
        fac = list(cfl(w))
        if len(fac) == 1:
            tab[w] = {len(piv): 1}
            piv.append(w)
        else:
            u = fac[0]
            v = w[len(u) :]
            l = Counter(shuffle(u, v))
            a = l.pop(w)
            assert all(y < w for y in l)
            row = {}
            for y, b in l.items():
                plus(row, tab[y], -Q(b, a))
            plus(row, mul(old[u], old[v]), Q(1, a))
            tab[w] = row
    return tab, piv


def ordinary(k, old):
    for j in range(1, k // 2 + 1):
        for u in words(j):
            if not good(u) and u != (8,):
                continue
            for v in words(k - j):
                if not good(v) or (2 * j == k and v > u):
                    continue
                l = Counter()
                for w, c in stuff(blocks(u), blocks(v)):
                    l[toword(w)] += c
                yield l, mul(old[u], old[v])


def standard(k, old):
    yield from ordinary(k, old)
    for f in (dist, dual):
        for r in f(k):
            yield r, {}


def independent(rows, count):
    # The prime only selects a subsystem. We solve it over Q.
    prime = 10009
    m = nmod_mat(count, len(rows), prime)
    for j, row in enumerate(rows):
        for i, b in row.items():
            if isinstance(i, int):
                q = Q(b)
                m[i, j] = int(q.p) * pow(int(q.q), -1, prime) % prime
    m, rank = m.rref(inplace=True)
    chosen = []
    j = 0
    for i in range(rank):
        while not m[i, j]:
            j += 1
        chosen.append(rows[j])
        j += 1
    return chosen


def reduce_level(k, old, signs, verbose):
    t, p = buildfull(k, old)
    col = len(p)

    def row(rel, const):
        z = {}
        for w, c in rel.items():
            plus(z, t[w], c)
        return plus(z, const, -1)

    rows = independent([row(r, c) for r, c in standard(k, old)], col)
    base = len(rows)
    rows.extend(row(r, c) for r, c in nonstandard(k))
    gain = len(rows) - base
    rows.extend(row(r, c) for r, c in constants(k, signs))
    assert len(rows) == col
    known = sorted({w for row in rows for w in row if isinstance(w, tuple)})
    pos = {w: i for i, w in enumerate(known)}
    M = fmpz_mat(col, col)
    R = fmpz_mat(col, len(known))
    for i, row in enumerate(rows):
        d = lcm(*(int(Q(c).q) for c in row.values()))
        for w, c in row.items():
            n = int(c * d)
            if isinstance(w, int):
                M[i, w] = n
            else:
                R[i, pos[w]] = -n

    if verbose:
        print(
            f"weight {k}, {col} Lyndon words, {base} standard + {gain} path relations, {len(known)} monomials",
            flush=True,
        )
    ans = M.solve(R)
    sub = []

    for i in range(col):
        z = {}
        for j, w in enumerate(known):
            c = ans[i, j]
            if c:
                z[w] = c
        sub.append(z)
    for w, r in t.items():
        f = {}
        for v, c in r.items():
            if isinstance(v, int):
                plus(f, sub[v], c)
            else:
                plus(f, {v: c})
        old[w] = f
    for w in words(k):
        s = old[conjugate(w)]

        for word, c in old[w].items():
            f = c
            for a in word:
                f *= signs[a]
            assert f == s.get(word, 0)


def converted(table, t, signs):
    # Arc from 1 to exp(i*pi/4) with tangents inherited from t.
    D1 = lin((1, monom(1, "h")), (Q(-1, 2), monom(1, "l")), (Q(1, 2), monom(1, "pi")))
    D0 = monom(Q(1, 4), "pi")
    D8 = plus(monom(-1, "l"), monom(Q(1, 2), "pi"))

    def expo(c, k):
        return lin((Q(1, factorial(k)), power(c, k)))

    def exp(c, g):
        return lambda w: expo(c, len(w)) if all(x == g for x in w) else {}

    def con(f, g):
        @memo(None)
        def h(w):
            out = {}
            for i in range(len(w) + 1):
                u = f(w[:i])
                if u:
                    plus(out, mul(u, g(w[i:])))
            return out

        return h

    first = con(exp(D1, 1), lambda w: t[rot(w, 1)])
    end = con(lambda w: lin(((-1) ** len(w), t[w[::-1]])), exp(D8, 8))
    arc = con(con(first, exp(D0, 0)), end)
    # For each term, tuple exponent of sqrt2, exponent of i, coefficient vector.
    phi = [[(0, 0, {j: 1, 4: -1})] for j in (8, 2, 6)]
    phi.extend([[(0, 1, {0: Q(-1, 2)})], [(0, 0, {0: Q(1, 2), 4: -1})]])
    for a, b, s in ((1, 5, -1), (3, 7, 1)):
        z = {a: Q(1, 4), b: Q(-1, 4)}
        phi.append([(1, 0, z)])
        phi.append([(0, 0, {a: Q(1, 2), b: Q(1, 2), 4: -1}), (1, 0, lin((s, z)))])
    tot = defaultdict(lambda: defaultdict(Q))

    for w, (c, d) in table.items():
        for items in product(*(phi[j] for j in w)):
            r = sum(x[0] for x in items)
            h = sum(x[1] for x in items)
            ops = [x[2] for x in items]
            data = pull(ops, tuple(range(len(ops))))
            for i, q in enumerate([Q(c), Q(d)]):
                if not q:
                    continue
                v = q * (2 ** ((r + i) // 2)) * (-1) ** (h // 2)
                for u, m in data.items():
                    tot[(r + i) % 2, h % 2][u] += v * m
    ans = defaultdict(Q)
    for (r, h), p in tot.items():
        for w, c in p.items():
            if not c:
                continue
            for z, m in arc(w).items():
                n = sum(int(signs[a] < 0) for a in z) + h
                ans[r, n % 2, z] += c * m * (-1) ** (n // 2)
    result = {}
    for (r, imag, z), c in ans.items():
        if not c:
            continue
        assert not imag and not any(a.startswith("other") for a in z)
        factors = (["r"] if r else []) + list(z)
        word = "*".join(factors or ["1"])
        result[word] = c
    return result


def reduce_level_four(table, verbose=False):
    """Return all coefficients of pi^4 P_1(4), indexed by TSV monomials."""
    t = initial()
    signs = {"pi": -1, "l": 1, "h": 1}
    for k in range(2, 5):
        reduce_level(k, t, signs, verbose)
    return converted(table, t, signs)
