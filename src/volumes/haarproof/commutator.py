"""Independent check of the iterated monodromy against the full degree-four real table."""

from flint import fmpq as Q
from flint import fmpq_poly as P


def check_degree_four(table):
    # Work in Q[Y]/(Y^2-2) with Y=sqrt(2). The three punctures are
    # t=0, t=1, t=Y-1 on the rational parameter curve for degree four.
    root = P([0, 1])
    modulus = root**2 - 2
    periods = (
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 0),
        (0, 0, 0),
        (0, 0, 0),
        (0, 0, root / 4),
        (0, 0, (2 - root) / 4),
        (0, 0, 0),
        (0, 0, 0),
    )

    def pair(u, v, j):
        return u[0] * v[j] - u[j] * v[0]

    ans = P()
    for word, (c, d) in table.items():
        if len(word) != 4:
            continue
        a, b, u, v = (periods[j] for j in word)
        z = pair(a, b, 1) * pair(u, v, 2) - pair(a, b, 2) * pair(u, v, 1)
        ans += (Q(c) + root * Q(d)) * z
    assert ans % modulus == 360
