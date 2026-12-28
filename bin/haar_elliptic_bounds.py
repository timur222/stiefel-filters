"""Rigorous intervals for C1 and D1 using Taylor series and Arb.

The script accepts the rational identities proved in volumes-haar-elliptic.md.
For a separate verification of those identities, run haar_elliptic.py.
"""

import argparse
from math import comb, factorial

from flint import arb, arb_poly, ctx
from haar_elliptic import Q, a, expected, m


def integrate(poly, j):
    # y=exp(-t), x=y/2. Integral of y^k * t^j against |dx| on t>0.
    return sum(
        c * Q(factorial(j), 2 * (k + 1) ** (j + 1)) for k, c in enumerate(poly.coeffs())
    )


def enclosure(d, n):
    if n < 1:
        raise ValueError("The order must be positive.")
    sg = (-1) ** (d // 2)
    S, R, D = expected(d)
    scale = 72 if d == 4 else 45

    def in_y(p):
        return arb_poly([arb(c) for c in p(a / 2).coeffs()])

    pi = arb.pi()
    log2 = arb(2).log()
    # Ordinary and complementary K, both truncated before the y^n term.
    h = Q(0)
    coeff = []
    comp = []
    for k in range(n):
        u = Q(comb(2 * k, k) ** 2, 32**k)
        coeff.append(arb(u))
        comp.append(arb(u) * (5 * log2 / 2 - h))
        # h(k)=2(H_{2k}-H_k)
        h += Q(1, (2 * k + 1) * (k + 1))
    A = arb_poly(coeff)
    B = arb_poly(comp)
    # K(x) = pi*A/2. K(1-x) = B + t*A/2 up to truncation.
    # W = W0 + t*W1 is the truncated rational and logarithmic weight.
    geom = arb_poly([arb(Q(1, 2**k)) for k in range(n)])
    series = arb_poly([arb(Q(1, (k + 1) * 2**k)) for k in range(n)])
    W1 = -in_y(R) * geom
    W0 = in_y(S) + W1 * log2 - sg * in_y(R(m)) * series
    total = arb(D)
    for j in range(d + 1):
        poly = sg * comb(d, j) * (B ** (d - j)) * ((A * arb(0.5)) ** j)
        if j == 0:
            poly += (A * (pi / 2)) ** d
        total += integrate(poly * W0, j) + integrate(poly * W1, j + 1)
    # A uniform bound on the omitted infinite tails after integration.
    M = sum(abs(c) for c in S.coeffs()) + 2 * sum(abs(c) for c in R.coeffs())
    moment = sum(
        comb(d, j) * 4 ** (d - j) * factorial(j) * (j + 3) for j in range(d + 1)
    )
    error = Q((d + 1) * moment, 2**n) * M
    return (total + arb(0, error)) / (scale * pi**4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=256)
    n = parser.parse_args().order
    ctx.prec = n + 96
    for d, name in ((4, "C1"), (6, "D1")):
        print(name, enclosure(d, n))
