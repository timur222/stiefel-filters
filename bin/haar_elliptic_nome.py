"""Rigorous exp(-pi) series for C1 and D1. See volumes-haar-elliptic.md."""

import argparse
from math import comb, factorial, isqrt

from flint import arb, ctx, fmpq_series
from haar_elliptic import Q, expected


def at(p, x):
    val = fmpq_series([0])
    for c in reversed(p.coeffs()):
        val = val * x + c
    return val


def power_series(d, order):
    """Truncate the q expansions immediately before degree order."""
    ctx.cap = order
    S, R, _ = expected(d)
    sg = (-1) ** (d // 2)
    a = [Q(0)] * order
    b = [Q(0)] * order
    z = [Q(0)] * order
    z[0] = Q(1)
    for k in range(1, isqrt(order - 1) + 1):
        z[k * k] = Q(2)
    for k in range(1, order):
        for j in range(1, (order - 1) // k + 1):
            a[k * j] += Q(8 * (-1) ** (k + j + 1), j)
            if k % 2 and j % 2:
                b[k * j] -= Q(16, j)
    A, B, Z = map(fmpq_series, (a, b, z))
    X = 16 * fmpq_series([0, 1]) * A.exp()
    Y = 1 - X
    assert not (Y - B.exp()).coeffs()
    H = Z ** (2 * d + 4)
    T = X * at(R, X)
    P = H * (X * Y * at(S, X) + T * A + sg * Y * at(R, Y) * B)
    L = H * T
    return P, L


def enclosure(d, order):
    if order < 2:
        raise ValueError("The order must be at least two.")
    P, L = power_series(d, order)
    S, R, D = expected(d)
    sg = (-1) ** (d // 2)
    pi = arb.pi()
    y = (-pi).exp()
    log16 = arb(16).log()

    def moment(j, n):
        return sum(
            comb(j, k) * factorial(k) * pi ** (j - k) / n ** (k + 1)
            for k in range(j + 1)
        )

    value = arb(0)
    for n in range(order - 1, 0, -1):
        moment0 = moment(0, n) + sg * moment(d, n) / pi**d
        moment1 = moment(1, n) + sg * moment(d + 1, n) / pi**d
        value = y * (value + (arb(P[n]) + log16 * L[n]) * moment0 - arb(L[n]) * moment1)

    # Cauchy estimate on |q|=1/4 including a bound for the infinite tail.
    def norm(p):
        return sum(abs(c) * 221**j for j, c in enumerate(p.coeffs()))

    B1 = 2 ** (2 * d + 4) * 221 * norm(R)
    B0 = 2 ** (2 * d + 4) * 221**2 * norm(S) + 12 * B1
    m0 = moment(0, order) + moment(d, order) / pi**d
    m1 = moment(1, order) + moment(d + 1, order) / pi**d
    error = (
        ((arb(B0) + log16 * B1) * m0 + arb(B1) * m1) * (4 * y) ** order / (1 - 4 * y)
    )
    scale = 72 if d == 4 else 45
    return (
        arb(D) / pi**4 + pi ** (d - 4) / 2**d * (value + arb(0, error.upper()))
    ) / scale


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=128)
    n = parser.parse_args().order
    ctx.prec = 3 * n + 96
    for d, name in ((4, "C1"), (6, "D1")):
        print(name, enclosure(d, n))
