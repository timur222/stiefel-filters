"""Verify the universal coefficient of Li_3 in pi^4 times one Haar cell.

Run from any directory using Python and python-flint. Each check is
an identity of polynomials. No values of the parameter are sampled.
"""

import sys
from itertools import combinations
from pathlib import Path

from flint import fmpq_poly as P

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src" / "volumes"))
from haarproof import mellin as me

t = P([0, 1])
G = 1 - 8 * t * t - 8 * t**3


# Coordinate ring of the degree-five curve. The pair (a,b) means a+b*y.
class E:
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = P(a)
        self.b = P(b)

    def __add__(u, v):
        return E(u.a + v.a, u.b + v.b) if isinstance(v, E) else E(u.a + v, u.b)

    __radd__ = __add__

    def __sub__(u, v):
        return u + (-v)

    def __neg__(u):
        return E(-u.a, -u.b)

    def __rsub__(u, v):
        return -u + v

    def __mul__(u, v):
        return (
            E(u.a * v.a + G * u.b * v.b, u.a * v.b + u.b * v.a)
            if isinstance(v, E)
            else E(u.a * v, u.b * v)
        )

    __rmul__ = __mul__

    def __truediv__(u, v):
        return E(u.a / v, u.b / v)

    def __bool__(u):
        return bool(u.a) or bool(u.b)

    def __eq__(u, v):
        return not (u - v)

    def __pow__(u, n):
        if not n:
            return E(1)
        if n == 1:
            return u
        return (u * u) ** (n // 2) * (u if n % 2 else 1)

    def __repr__(u):
        return str((u.a, u.b))

    def bar(u):
        return E(u.a, -u.b)


def anchors5(j):
    y = E(0, 1)
    if j == 2:
        return [
            -t * (t**2 + 3 * t + 1) * (2 * t**3 - 2 * t**2 + 2 * t * y - 4 * t + y - 1),
            2 * t**6
            - 20 * t**5
            + 4 * t**4 * y
            - 38 * t**4
            - 2 * t**3 * y
            - 14 * t**3
            - 10 * t**2 * y
            + 8 * t**2
            - 6 * t * y
            + 6 * t
            - y
            + 1,
            E(2 * t * (t + 1) ** 3 * (t**2 + 3 * t + 1)),
            -((t + 1) ** 3) * (2 * t**3 - 2 * t**2 + 2 * t * y - 4 * t + y - 1),
        ]
    if j == 3:
        return [
            -t * (t + 1) * (2 * t + 1) * (-2 * t**2 - 2 * t + y - 1),
            2 * t**4 - 2 * t**2 * y - 2 * t * y + 2 * t - y + 1,
            E(2 * t * (t + 1) * (t**2 + 3 * t + 1)),
            -(2 * t + 1) * (t**2 + 3 * t + 1) * (-2 * t**2 - 2 * t + y - 1),
        ]
    if j == 4:
        return [
            -4
            * t
            * (t + 1) ** 3
            * (t**2 + 3 * t + 1)
            * (-4 * t**3 - 12 * t**2 - 8 * t + y - 1),
            -((2 * t + 1) ** 2)
            * (
                -8 * t**6
                - 48 * t**5
                - 104 * t**4
                + 4 * t**3 * y
                - 96 * t**3
                + 12 * t**2 * y
                - 40 * t**2
                + 8 * t * y
                - 8 * t
                + y
                - 1
            ),
            E(8 * t * (t + 1) ** 3 * (2 * t + 1) ** 2 * (t**2 + 3 * t + 1)),
        ]


def validate5(j, a):
    """Check all four or three anchors against the contact formulas."""
    y = E(0, 1)
    H = 8 * t**4 + 12 * t**3 + 8 * t**2 + 4 * t + 1
    V = (1 + 2 * t) ** 2 * y
    B = H - 8 * t * t * (1 + t) ** 4
    N = B - V
    D = B + V
    K = H - 8 * t * t * (1 + 2 * t) * (1 + t) ** 2
    # A, X2, X3=A/X2, X4, 1
    one = E(1)
    A = N, D
    contacts = {
        2: (N * (H + V), D * (H - V)),
        3: (H - V, H + V),
        4: (N * (K + V), D * (K - V)),
        5: (one, one),
    }
    u, v = contacts[j]
    w, z = contacts[j + 1]
    for i, (p, q) in enumerate([A, (E(), one), (one, E()), (one, one)][: len(a)]):
        assert a[i] * v * (w * q - p * z) == a[2] * z * (u * q - p * v)


def shape(a):
    # A=q/p and the positive Jacobian for dA is p^2.
    u, v, w = a[:3]
    q, p = v - u, w - u
    if len(a) == 4:
        q *= a[3] - w
        p *= a[3] - v
    return q, p


def H(q, p):
    """Numerator and denominator of H(q/p)."""
    coeff = (90, -45, 1068, 8619, 30834, 65415, 81732, 55566, 15876)
    z = q - p
    num = sum(coeff[abs(i - 8)] * z**i * p ** (16 - i) for i in range(17))
    return num, 2 * z**9 * p**7


def check(a, ring=P):
    M = len(a)
    q, p = shape(a)
    U, V = H(q, p), H(p - q, p)
    W = (-U[0] * V[1] - V[0] * U[1], U[1] * V[1])
    omega = {(0, 1): U, (2, 3): U, (0, 2): W, (1, 3): W, (1, 2): V, (0, 3): V}
    pre = -(p**2) / 8
    for v, w in combinations(a, 2):
        pre *= (v - w) ** 2

    terms = {(r, s): v for (r, s, b), v in me.polynomial(a, ring).items() if b == 2}
    assert all(1 <= r <= 23 and 1 <= s <= 23 for r, s in terms)
    den = []
    data = []
    for i in range(M):
        d, shift = me.weights(a, i, 1, ring)
        den.append(d)
        data.append({r: shift(r)[0] for r in range(1, 24)})
    for i in range(M):
        z = {
            s: sum(c * data[i][r] for (r, v), c in terms.items() if v == s)
            for s in range(1, 24)
        }
        for j in range(i + 1, M):
            num = sum(c * data[j][s] for s, c in z.items()) * pre
            u, v = omega[i, j]
            assert num * v == u * den[i] * den[j]
        if M == 3:
            # The extra pi^2 log(a_i) term comes from q>=18 in (5).
            u, v = omega[i, 3]
            d = den[0] * den[1] * den[2]
            s = sum(
                sum(z[h] * data[j][h] for h in range(18, 24)) * den[j - 1] * den[j - 2]
                for j in range(3)
            )
            assert pre * s * v == -u * d * den[i]


def main():
    check([P([1]), 1 + t, P([2])])
    print("Universal coefficient identities verified with A variable.")
    for case in ("2", "3r", "3m", "4r", "4m"):
        check(me.anchors(case))
        print("Verified", case)
    for j in (2, 3, 4):
        a = anchors5(j)
        validate5(j, a)
        check(a, E)
        print("Verified degree 5, cell", j)


if __name__ == "__main__":
    main()
