"""Reduction of the real iterated integrals with letters -1,0,1."""
from collections import defaultdict

from itertools import product
from flint import fmpq as Q
from .words import shuffle
from flint import fmpq_mat

from collections import Counter

alphabet = (-1, 0, 1)
names = [
    ["1"],
    ["l"],
    ["l*l", "p"],
    ["l*l*l", "l*p", "Z"],
    ["l*l*l*l", "l*l*p", "l*Z", "p*p", "Li4(1/2)"],
]
monoms = [
    [(0, 0, 0, 0)],
    [(1, 0, 0, 0)],
    [(2, 0, 0, 0), (0, 1, 0, 0)],
    [(3, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0)],
    [(4, 0, 0, 0), (2, 1, 0, 0), (1, 0, 1, 0), (0, 2, 0, 0), (0, 0, 0, 1)],
]


def multiply(v, w, k, j):
    r = [Q(0)] * len(monoms[k + j])
    for a, c in zip(monoms[k], v):
        for b, d in zip(monoms[j], w):
            r[monoms[k + j].index(tuple(x + y for x, y in zip(a, b)))] += c * d
    return r


def indices(w):
    s = 1
    k = 1
    v = []
    for a in w:
        if a == 0:
            k += 1
        else:
            v.append((k, s * a))
            k = 1
            s = a
    assert k == 1
    return tuple(v)


def toword(ind):
    s = 1
    w = ()
    for k, b in ind:
        s *= b
        w += (0,) * (k - 1) + (s,)
    return w


def stuffle(a, b):
    if not a or not b:
        yield a + b, 1
        return
    for v, n in stuffle(a[1:], b):
        yield a[:1] + v, n
    for v, n in stuffle(a, b[1:]):
        yield b[:1] + v, n
    for v, n in stuffle(a[1:], b[1:]):
        yield ((a[0][0] + b[0][0], a[0][1] * b[0][1]),) + v, -n


def pull(w, phi):
    a = Counter({(): 1})
    for i in w:
        a = Counter({u + (b,): c * d for u, c in a.items() for b, d in phi[i].items()})
    return a


def good(w):
    return w[0] != 1 and w[-1] != 0


def relations(k, values):
    for j in range(1, 1 + k // 2):
        for u in product(alphabet, repeat=j):
            for v in product(alphabet, repeat=k - j):
                y = multiply(values[u], values[v], j, k - j)
                yield Counter(shuffle(u, v)), y
                if good(u) and good(v):
                    expr = Counter()
                    for a, d in stuffle(indices(u), indices(v)):
                        expr[toword(a)] += d
                    yield expr, y
    zero = [Q(0)] * len(monoms[k])
    for w in product(alphabet, repeat=k):
        if not good(w):
            continue
        dual = pull(w[::-1], {0: {1: 1, -1: -1}, 1: {0: 1, -1: -1}, -1: {-1: -1}})
        dual[w] -= (-1) ** k
        yield dual, zero
        if -1 not in w:
            dup = pull(w, {0: {0: 2}, 1: {1: 1, -1: 1}})
            dup[w] -= 1
            yield dup, zero
    if k == 1:
        yield {(0,): 1}, [0]
        yield {(1,): 1}, [0]
        yield {(-1,): 1}, [1]
    if k == 2:
        yield {(0, 1): 1}, [0, -Q(1, 6)]
    if k == 3:
        yield {(0, 0, 1): 1}, [0, 0, -1]
    if k == 4:
        yield {(0, 0, 0, 1): 1}, [0, 0, 0, -Q(1, 90), 0]
        yield pull((0, 0, 0, 1), {0: {0: 1, -1: -1}, 1: {-1: -1}}), [0, 0, 0, 0, -1]


def solve(verbose=False):
    values = {(): [Q(1)]}
    for k in range(1, 5):
        seq = list(product(alphabet, repeat=k))
        rows = [[f.get(w, 0) for w in seq] + v for f, v in relations(k, values)]
        R, rank = fmpq_mat(rows).rref()
        if verbose:
            print("weight", k, len(rows), rank, len(seq))
        if rank != len(seq):
            raise ValueError((k, rank))
        for i, w in enumerate(seq):
            assert R[i, i] == 1
            values[w] = [R[i, j] for j in range(rank, R.ncols())]
    return values


def reduce_level_two(data, verbose=False):
    values = solve(verbose=verbose)
    out = defaultdict(Q)
    for w, c in data.items():
        for k, r in zip(names[len(w)], values[w]):
            out[k] += r * c
    return {k: v for k, v in out.items() if v}
