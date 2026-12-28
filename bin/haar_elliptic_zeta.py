"""Logarithmic elliptic moment from zeta(5) and a Bessel series."""

import argparse
from math import factorial

from flint import arb, ctx
from flint import fmpq as Q


def coefficients(n):
    def divsum(k):
        a = [Q(0)] * (n + 1)
        for i in range(1, n + 1):
            v = Q(1, i**k)
            for j in range(i, n + 1, i):
                a[j] += v
        return a

    s1, s5 = divsum(1), divsum(5)
    b = [Q(0)] * (n + 1)
    for i in range(1, n + 1):
        for j in range(1, n // i + 1):
            b[i * j] += s1[i] * s5[j]
    return [
        sum(
            Q(v, 64) * b[k // (2**j)]
            for j, v in enumerate((48, -81, 0, 36, -3))
            if k % (2**j) == 0
        )
        for k in range(n + 1)
    ]


def moment(n):
    if n < 9:
        raise ValueError("n must be at least 9")
    pi = arb.pi()
    term = 7 * pi**6 / 960 - (31 * pi**6 / 1280 + 45 * arb(2).log() / 2) * arb(5).zeta()
    print("Zeta contribution", term)
    total = 0
    for k, c in enumerate(coefficients(n)):
        if k:
            z = arb(k).sqrt()
            total += c * k * k * z * (2 * pi * z).bessel_k(5)
    value = term - 32 * pi**5 * total
    print("Partial sum", value)
    u = 2 * pi * arb(n).sqrt()
    gamma = factorial(10) * (-u).exp() * sum(u**j / factorial(j) for j in range(11))
    tail = 192 * pi**5 * gamma / (2 * pi) ** 11
    return value + arb(0, tail.upper())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=128)
    n = parser.parse_args().order
    ctx.prec = 192
    print("Enclosure", moment(n))
