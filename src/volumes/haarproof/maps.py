"""Rational maps supported on five finite letters and infinity."""

from itertools import combinations_with_replacement
from flint import fmpq as Q
from .mellin import x
from .formula import Rat, one

S = tuple(map(Q, (0, 1, -1, -2, "-1/2")))


def sets(m, alphabet=S):
    def pp(T):
        a = one
        for t in T:
            a = a * (x - t)
        return a

    return [
        (ss, pp(ss))
        for l in range(0, m + 1)
        for ss in combinations_with_replacement(alphabet, l)
    ]


def generate(alphabet=S):
    """Enumerate A+B+C=0 up to scaling, then normalize 0 < A/(-C) < 1.
    Two maximal-degree polynomials are monic before solving for their
    multipliers. Riemann-Hurwitz bounds the degree by four.
    """
    c = sets(len(alphabet) - 1, alphabet)
    out = {}
    for i, (l, a) in enumerate(c):
        for j, (r, b) in enumerate(c[:i]):
            if len(l) != len(r) or set(l) & set(r):
                continue
            for z, d in c[:j]:
                if set(z) & (set(l) | set(r)):
                    continue
                if len(set(l + r + z)) + (len(z) < len(l)) < len(l) + 2:
                    continue
                k = -d(l[0]) / b(l[0])
                t = -d(r[0]) / a(r[0])
                if t * a + k * b + d:
                    continue
                p = [t * a, k * b, d]
                s = Q(1, 2)
                if sum(v(s) > 0 for v in p) == 1:
                    p = [-v for v in p]
                p.sort(key=lambda v: v(s))
                for h in p[1:]:
                    tt = Rat(h, -p[0])
                    out[str(tt)] = tt
    return list(out.values())
