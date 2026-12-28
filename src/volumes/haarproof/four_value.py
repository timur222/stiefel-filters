"""Interval evaluation of real degree-four words via power-log series."""

from collections import defaultdict

from flint import arb, ctx
from .four import FORMS


def coefficient(p, upper):
    a, b, c = (arb(p[i]) for i in range(3))
    if not upper:
        return [a, b, c]
    # Reduce the constant coefficient modulo rho^2 = 1 - 2 rho first.
    rho = arb(2).sqrt() - 1
    return [a + c + (b - 2 * c) * rho, -b - 2 * c * rho, c]


def kernel(i, upper):
    """Multiply the pulled-back form by s, with t=delta*s or rho-delta*s."""
    num, den = FORMS[i]
    p, q = (coefficient(r, upper) for r in (num, den))
    d = (arb(2).sqrt() - 1) / 2
    p = [arb(0), p[0], p[1]]
    if upper:
        p = [-v for v in p]
    if q[0].is_zero():
        p, q = p[1:] + [arb(0)], q[1:] + [arb(0)]
    assert not q[0].contains(0)
    return (
        [v * d**j / q[0] for j, v in enumerate(p)],
        [-v * d**j / q[0] for j, v in enumerate(q)],
    )


def apply(kern, f, N):
    """Integrate one more form. f[k][m] multiplies s^m log(delta*s)^k."""
    a, b = kern
    K = len(f)
    h = [[arb(0)] * (N + 1) for _ in range(K + 1)]
    for k, row in enumerate(f):
        g = h[k]
        for j, c in enumerate(a):
            if not c.is_zero():
                for m in range(j, N + 1):
                    g[m] += c * row[m - j]
        if b[2].is_zero():
            if not b[1].is_zero():
                for m in range(1, N + 1):
                    g[m] += b[1] * g[m - 1]
        else:
            g[1] += b[1] * g[0]
            for m in range(2, N + 1):
                g[m] += b[1] * g[m - 1] + b[2] * g[m - 2]
    for k in range(K, 0, -1):
        h[k][0] = h[k - 1][0] / k
    h[0][0] = arb(0)
    if h[K][0].is_zero():
        h.pop()
    top = len(h) - 1
    for m in range(1, N + 1):
        h[top][m] /= m
        for k in range(top - 1, -1, -1):
            h[k][m] = (h[k][m] - (k + 1) * h[k + 1][m]) / m
    return h


def segment(words, upper, N):
    kernels = [kernel(i, upper) for i in range(len(FORMS))]
    L = ((arb(2).sqrt() - 1) / 2).log()
    error = arb(0, arb(2) ** (30 - N))
    needed = {w[j:] for w in words for j in range(len(w) + 1)}
    result = {}

    # Depth-first traversal permits discarding the Taylor coefficients of
    # each branch. Only the interval for the value at the midpoint is kept.
    def visit(w, h):
        v = arb(0)
        for row in reversed(h):
            v = v * L + sum(row)
        result[w] = v + error if w else arb(1)
        for i, kern in enumerate(kernels):
            u = (i,) + w
            if u in needed:
                visit(u, apply(kern, h, N))

    visit((), [[arb(1)] + [arb(0)] * N])
    return result


def value(table, digits):
    ctx.dps = digits + 55
    N = ctx.prec + 48
    left, right = set(), set()
    for w in table:
        for i in range(len(w) + 1):
            left.add(w[i:])
            right.add(w[:i][::-1])
    a, b = segment(left, False, N), segment(right, True, N)
    values = defaultdict(arb)
    for w, (u, v) in table.items():
        I = sum((-1) ** i * b[w[:i][::-1]] * a[w[i:]] for i in range(len(w) + 1))
        values[len(w)] += (arb(u) + arb(v) * arb(2).sqrt()) * I
    p = sum(values.values()) / arb.pi() ** 4
    if not p.is_finite() or p.rad() >= arb(10) ** (-digits):
        raise ArithmeticError(f"Insufficient precision: {p}")
    return p, dict(values)
