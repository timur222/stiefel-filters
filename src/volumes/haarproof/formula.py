"""Rational functions of the shape parameter and the summed Mellin residues."""

from collections import defaultdict
from flint import fmpq_poly as P, fmpq as Q
from .mellin import prefactor

one = P([1])


class Rat:
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=1):
        a, b = P(a), P(b)
        if not b:
            raise ZeroDivisionError
        if not a:
            self.a, self.b = P(), one
            return
        if b.degree() == 0:
            self.a, self.b = a / b[0], one
            return
        g = a.gcd(b)
        a, b = a // g, b // g
        self.a, self.b = a / b[b.degree()], b / b[b.degree()]

    def __add__(self, t):
        if not isinstance(t, Rat):
            t = Rat(t)
        if not t.a:
            return self
        if not self.a:
            return t
        if self.b == t.b:
            return Rat(self.a + t.a, self.b)
        return Rat(self.a * t.b + self.b * t.a, t.b * self.b)

    __radd__ = __add__

    def __neg__(self):
        return Rat(-self.a, self.b)

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return t + (-self)

    def __mul__(self, t):
        if not isinstance(t, Rat):
            return Rat(self.a * t, self.b)
        return Rat(self.a * t.a, self.b * t.b)

    __rmul__ = __mul__

    def __truediv__(self, t):
        if not isinstance(t, Rat):
            return Rat(self.a, self.b * t)
        return Rat(self.a * t.b, self.b * t.a)

    def __pow__(self, n):
        if n < 0:
            return Rat(self.b ** (-n), self.a ** (-n))
        return Rat(self.a**n, self.b**n)

    def __bool__(self):
        return bool(self.a)

    def __repr__(self):
        return f"({self.a})/({self.b})"

    def __call__(self, y):
        return self.a(y) / self.b(y)

    def complexity(self):
        return self.a.degree(), self.b.factor()


def negative_polylogs(t):
    # Li_{-n}(t) using Eulerian numbers.
    u = t / (1 - t)
    e = [Q(1)]
    yield u
    for n in range(1, 11):
        e = [
            (j + 1) * v + (n - j) * w for j, (v, w) in enumerate(zip(e + [0], [0] + e))
        ]
        v = Rat()
        for c in reversed(e):
            v = v * t + c
        yield u * v / (1 - t) ** n


def reduce_result(result):
    a, den, data = result
    pre = prefactor(a)
    out = defaultdict(Rat)
    for (i, j), (c, l) in data.items():
        g = Rat(pre, den[i] * den[j])
        t = Rat(a[i], a[j])
        powers = {m: t**m for m in set(k[0] for k in c)}
        zz = list(negative_polylogs(t)) if i < j else []
        for (m, pi, log), p in c.items():
            b = 1 if i <= j else -1
            if i == j and log:
                continue
            u, v = (min(i, j), max(i, j)) if log else (-1, -1)
            out[u, v, pi, log, 0] += g * p * powers[m] * (b**log)
        for (m, log), p in l.items():
            if m > 0:
                out[i, j, 0, log, m] += g * p
            else:
                u, v = (i, j) if log else (-1, -1)
                out[u, v, 0, log, 0] += g * p * zz[-m]
    return {k: v for k, v in out.items() if v}
