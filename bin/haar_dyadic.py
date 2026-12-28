"""Exact R_M(n) in the dyadic cyclotomic field. See volumes-haar-angles.md §5."""

from argparse import ArgumentParser
from itertools import combinations
from math import prod

from flint import arb, ctx, fmpq_poly, fmpz_poly


def contacts(z, n):
    """Enclose S_j. Only the cell decisions require numerical work."""
    steps = []
    a = z
    for _ in range(32):
        if abs(a - 1) < arb(2) ** (32 - ctx.prec):
            break
        steps.append((a, (1 + a) ** 2 / 4))
        a = 2 * a.sqrt() / (1 + a)
    out = [None] * n
    for j in range(1, (n + 1) // 2):
        # z_m S_j(1) <= u_m <= S_j(1) for 2j<n.
        u = a.union(arb(1)) * (arb.pi() * j / (2 * n)).cot() ** 2
        for ell, w in reversed(steps):
            u = u * (u * w + ell) / (1 + u)
        out[j] = u / z
        out[n - j] = 1 / out[j]
    if n % 2 == 0:
        out[n // 2] = arb(1)
    return out[1:]


def is_contact(M, a, d, e, b, n):
    """Exact tie check on y^2=x(x-1)(x-A). Points are (u,v*y0), y0^2=g."""
    X = fmpq_poly([0, 1])
    mod = X**M + 1
    q, p, r = d - a, e - a, e - d

    def quotient(h, k):
        gcd, inv, _ = k.xgcd(mod)
        assert gcd == 1
        return (h * inv) % mod

    def position(j):
        return quotient(
            X ** (q - j) * (X ** (a + j) - 1) * (X**r - 1),
            (X ** (p - j) - 1) * (X**d - 1),
        )

    A, x = position(0), position(b)
    g = (x * (x - 1) * (x - A)) % mod

    def add(P, Q):
        if P is None or Q is None:
            return P if Q is None else Q
        u, v = P
        s, t = Q
        if u != s:
            slope = quotient(v - t, u - s)
        elif v + t == 0:
            return None
        else:
            slope = quotient(3 * u**2 - 2 * (1 + A) * u + A, 2 * v * g)
        xx = (g * slope**2 + 1 + A - u - s) % mod
        return xx, (slope * (u - xx) - v) % mod

    P = (x, fmpq_poly([1]))
    Q = None
    for bit in bin(2 * n)[2:]:
        Q = add(Q, Q)
        if bit == "1":
            Q = add(Q, P)
    return Q is None


def cells(L, a, d, e, n):
    """Fixed labels 0,a,d,e. Assign b,c among a+2,a+4,...,d-2."""
    q, p, r = d - a, e - a, e - d
    z = (L[a] * L[r] / (L[d] * L[p])).sqrt()
    h = z * L[d] / L[a]
    k = [h * s for s in contacts(z, n)]
    bins = [[] for _ in range(n)]
    for b in range(2, q, 2):
        t = L[q - b] / L[b]
        for j, v in enumerate(k, 1):
            if t > v:
                bins[j - 1].append(a + b)
                break
            if t < v:
                continue
            if sum(t.overlaps(x) for x in k) == 1 and is_contact(
                len(L) // 2, a, d, e, b, n
            ):
                # The exact contact belongs to both adjacent cells.
                bins[j - 1].append(a + b)
                bins[j].append(a + b)
                break
            raise ArithmeticError(
                f"unresolved contact at {a=}, {d=}, {e=}, {b=}, {j=}. Increase --bits."
            )
        else:
            bins[-1].append(a + b)
    return bins


def midpoint(n, M):
    """Return integer coefficients in the real basis 1, 2 cos(j pi / M)."""
    if n < 1 or M < 8 or M & (M - 1):
        raise ValueError("expected n>=1 and M=2^k, k>=3")
    X = fmpz_poly([0, 1])
    mod = X**M + 1
    Z = [X**j % mod for j in range(2 * M)]
    C = [2 - Z[j] - Z[-j] for j in range(2 * M)]
    L = [(arb.pi() * j / (2 * M)).sin() for j in range(2 * M)]
    total = fmpz_poly()
    for a, d, e in combinations(range(1, 2 * M, 2), 3):
        if d - a < 6:
            continue
        fixed = (0, a, d, e)
        pair_sum = fmpz_poly()
        for cell in cells(L, a, d, e, n):
            if len(cell) < 2:
                continue
            s, u, v = fmpz_poly(), fmpz_poly(), fmpz_poly()
            for b in cell:
                w = prod(C[b - i] for i in fixed) % mod
                s += w
                u += w * Z[b]
                v += w * Z[-b]
            pair_sum += s * s - u * v
        W = prod(C[j - i] for i, j in combinations(fixed, 2)) % mod
        total += (W * (pair_sum % mod)) % mod
    assert all(total[j] == -total[M - j] for j in range(1, M))
    return [int(total[j]) for j in range(M // 2)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int)
    parser.add_argument("M", type=int, nargs="+")
    parser.add_argument("--bits", type=int, default=224)
    args = parser.parse_args()
    if args.bits < 96:
        parser.error("--bits must be at least 96")
    ctx.prec = args.bits
    for M in args.M:
        a = midpoint(args.degree, M)
        print(f"M={M}, denominator={6 * M**5}, coefficients={a}")
        t = a[0] + sum(2 * (arb.pi() * j / M).cos() * a[j] for j in range(1, len(a)))
        print("R_M =", t / (6 * M**5))


if __name__ == "__main__":
    main()
