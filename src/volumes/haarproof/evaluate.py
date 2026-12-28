"""Independent interval check of endpoint word values by path subdivision."""

from functools import lru_cache
from math import factorial
from collections import defaultdict
from flint import fmpq as Q
from .words import shuffle
from flint import ctx, arb
from collections import Counter


def split_words(data):
    h = defaultdict(Q)
    for w, c in data.items():
        for k in range(len(w) + 1):
            h[tuple(1 - a for a in reversed(w[:k])), w[k:]] += (-1) ** k * c
    return {k: v for k, v in h.items() if v}


def point(x, N):
    x = arb(x)
    E = arb(0, 3 * (arb(2) / 3) ** (N + 1))

    @lru_cache(None)
    def series_at(w):
        if not w:
            return [arb(1)] + [arb(0)] * N
        v = series_at(w[1:])
        if not w[0]:
            return [arb(0)] + [v[j] / j for j in range(1, N + 1)]
        h = x / arb(w[0])
        assert abs(w[0]) >= (Q(1, 2) if x < arb("0.5") else Q(1))
        y = [arb(0)]
        p = arb(0)
        for j in range(1, N + 1):
            p = (p - v[j - 1]) * h
            y.append(p / j)
        return y

    @lru_cache(None)
    def value(w):
        if not w:
            return arb(1)
        if all(x == 0 for x in w):
            return x.log() ** len(w) / factorial(len(w))
        if w[-1] == 0:
            s = Counter(shuffle(w[:-1], (0,)))
            n = s.pop(w)
            return (
                value(w[:-1]) * x.log() - sum(q * value(v) for v, q in s.items())
            ) / n
        # The same rho=2/3 works for both real segments of the path.
        return sum(series_at(w)) + E

    return value


def values(data, dps):
    ctx.dps = dps + 60
    n = 6 * (dps + 30)
    left = point(Q(1, 3), n)
    right = point(Q(2, 3), n)
    bywt = defaultdict(arb)
    for (a, b), c in split_words(data).items():
        bywt[len(a) + len(b)] += arb(c) * right(a) * left(b)
    return dict(bywt)
