"""Exact verification of the angular moment in docs/volumes-haar-log.md."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb


def coefficients():
    # J_k as pairs of exponents of u,v, after integration in z.
    def moment(k):
        out = defaultdict(Q)
        for i, c in enumerate((1, -2, 1)):
            a = 2 * i + k
            for b in range(0, a + 1, 2):
                out[a - b, b + 1] += Q(c * comb(a, b), 16 * (b + 1) * 2**k)
        return out

    ans = defaultdict(Q)
    for k, sign in ((0, 1), (1, -1)):
        for (u, v), a in moment(k).items():
            for (p, q), b in moment(2 - k).items():
                ans[u + p, v + q] += sign * a * b
    assert all(
        not c or (u % 2 == v % 2 == 0 and u + v <= 12) for (u, v), c in ans.items()
    )
    return {(u // 2, v // 2): c for (u, v), c in ans.items() if c}


def verify():
    angle = Q(
        sum(
            (-1) ** k * comb(34, 23 - k) * comb(5 + k, 5) * comb(17 - k, 5)
            for k in range(13)
        ),
        96,
    )
    assert angle == Q(102796155, 2)
    d = coefficients()
    assert -(16**15) * angle * sum(c / 4 ** (u + v) for (u, v), c in d.items()) == -Q(
        930038957182606639104, 5
    )
    result = [Q(0)] * 7
    for (u, v), c in d.items():
        # Average X^u(1-X)^v at X = cos(phi)^2 for n > 6.
        avg = sum(
            (-1) ** j * comb(v, j) * Q(comb(2 * (u + j), u + j), 4 ** (u + j))
            for j in range(v + 1)
        )
        # Expand (1-s)^u s^v.
        for j in range(u + 1):
            result[j + v] += c * avg * (-1) ** j * comb(u, j)
    assert [v * 235929600 for v in result] == [0, 0, 17325, -28560, 26640, -13056, 3200]
    assert 16**15 * angle / 235929600 == Q(1255839641257377792, 5)
    print(
        "Verified the exact angular factor, the n=2 cell and the polynomial for every n >= 7."
    )


def extract(case):
    """Return the coefficients of 1, log 2, log r, pi^2, zeta(3),
    pi^2 log 2 and pi^2 log r at r^(3n-1) for the chosen cell.
    """
    import sys
    from functools import lru_cache
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src/volumes"))
    from haarproof import mellin, formula
    from flint import fmpq_series as S, ctx, fmpq as Q

    ctx.cap = 128
    data = mellin.calc(case)
    a, _, _ = data
    out = formula.reduce_result(data)
    power = 3 * int(case[0]) - 1

    def lc(t):
        v = t.valuation()
        u = S(t.coeffs()[v:])
        m = {Q(1): 0, Q(2): 1, Q(1, 2): -1, Q(4): 2}[u[0]]
        return (u / u[0]).log(), m, v

    def I(f):
        assert not f[0]
        return S(f.coeffs()[1:]).integral()

    @lru_cache(None)
    def terms(i, j):
        if i < 0:
            return {0: [S(1), S(), S(), S(), S()]}, (S(), 0, 0)
        t = formula.Rat(a[i], a[j])
        T = S(t.a.coeffs()) / S(t.b.coeffs())
        L = lc(T)
        h, m, v = lc(1 - T)
        D = S(L[2]) + S([0] + L[0].derivative().coeffs())
        # Each component is a rational Taylor series. Li_1(T) = -log(1-T).
        V = {0: [S(1), S(), S(), S(), S()], 1: [-h, S(-m), S(-v), S(), S()]}
        for k in (2, 3):
            u, b, c, p, z = V[k - 1]
            c = I(D * c)
            V[k] = [
                I(D * u - c),
                I(D * b),
                c,
                I(D * p) + Q(int(k == 2 and T[0] == 1), 6),
                I(D * z) + int(k == 3 and T[0] == 1),
            ]
        return V, L

    res = [S() for _ in range(7)]
    # Multiply all residues by r^64 before summing.
    shift = 64
    for (i, j, pi, log, k), R in out.items():
        r = S(R.b.coeffs()).valuation()
        u = S(R.a.coeffs()) / S(R.b.right_shift(r).coeffs())
        assert r <= shift
        V, (l, m, v) = terms(i, j)
        f = V[k]
        a0, a1, a2, a3, a4 = f
        if pi:
            assert not k
            vec = [0, 0, 0, l, 0, m, v] if log else [0, 0, 0, S(1)]
        elif log:
            assert not ((m or v) and (a1 or a2 or a4))
            vec = [
                a0 * l,
                a1 * l + a0 * m,
                a2 * l + a0 * v,
                a3 * l,
                a4 * l,
                a3 * m,
                a3 * v,
            ]
        else:
            vec = f
        for t, y in enumerate(vec):
            if y:
                assert (u * y).prec > r + power
                res[t] += S(
                    [0] * (shift - r) + (u * y).coeffs(), prec=shift + power + 1
                )
    assert all(not x or x.valuation() == shift + power for x in res)
    return [x[shift + power] for x in res]


def verify_small_A():
    from flint import fmpq as Q

    c, d = -Q(428643783451, 61471872), Q(6799, 3)
    b, e = Q(2689305801185471, 189333365760), -Q(383929, 90)
    u, v = -Q(501545286484294117, 42600007296000), Q(20397)
    # C = c + d*pi^2, B = b + e*pi^2, D = u + v*zeta(3).
    # At n=2 both cells contribute equally and A=r^2.
    assert extract("2") == [b - u, 0, -2 * c, e, -v, 0, -2 * d]
    # At n=3, A ~ 2r^3 and A^2 dA ~ 24r^8 dr.
    right = extract("3r")
    middle = extract("3m")
    total = [(2 * x + y) / 24 for x, y in zip(right, middle)]
    assert total == [b - 2 * u, -c, -3 * c, e, -2 * v, -d, -3 * d]
    print("Verified both orders at A=0 in degrees 2 and 3.")


if __name__ == "__main__":
    verify()
    verify_small_A()
