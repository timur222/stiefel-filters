"""Two local nome expansions for the genus-one Haar volume, all degrees."""

from collections import defaultdict
from itertools import permutations
from math import isqrt
from time import monotonic

from flint import arb, arb_series as S, fmpq_series as T, ctx, fmpq as Q
from . import mellin


def shift(f, k):
    """Multiply by z^k, removing negative powers known to vanish."""
    cs = f.coeffs()
    if k >= 0:
        return type(f)([0] * k + cs, prec=min(ctx.cap, f.prec + k))
    assert f.prec + k > 0 and all(
        (not c) if isinstance(c, Q) else c.contains(0) for c in cs[:-k]
    )
    return type(f)(cs[-k:], prec=f.prec + k)


def valuation(f):
    if isinstance(f, T):
        assert f
        return f.valuation()
    for i, c in enumerate(f.coeffs()):
        if not c.contains(0):
            return i
        if not c.is_exact():
            # Only use this for theta differences with known integer order.
            continue
    raise ArithmeticError("Could not resolve a leading coefficient")


def ratio(a, b):
    v = valuation(b)
    return shift(a, -v) / shift(b, -v)


def theta(n, j, chart):
    exact = chart == "p" or n in (2, 3)
    a = [Q(0) if exact else arb(0)] * ctx.cap
    if chart == "q":
        a[0] = Q(1) if exact else arb(1)
        for m in range(1, isqrt(ctx.cap - 1) + 1):
            if exact:
                a[m * m] = Q(
                    ((2, 0, -2, 0) if n == 2 else (2, 1, -1, -2, -1, 1))[
                        j * m % (2 * n)
                    ]
                )
            else:
                a[m * m] = 2 * arb.cos_pi_fmpq(Q(j * m, n))
    else:
        bound = isqrt(ctx.cap // n) + 2
        for m in range(-bound, bound + 1):
            k = n * m * m + j * m
            if k < ctx.cap:
                a[k] += 1
    return T(a) if exact else S(a)


def anchors(n, j, chart):
    f0, fn = theta(n, 0, chart), theta(n, n, chart)

    def X(k):
        if k == n:
            return type(fn)(1)
        r = (fn * theta(n, n - k, chart) / (f0 * theta(n, k, chart))) ** 2
        return shift(r, n - k if chart == "p" else 0)

    A, l, h = X(0), X(j), X(j + 1)
    return [ratio(l - A, h - A), ratio(l, h), type(fn)(1)] + (
        [ratio(1 - l, 1 - h)] if j < n - 1 else []
    )


def prefactor(a, chart):
    rows = [
        [S(1), t, *([t**2] if len(a) == 4 else []), shift(t.derivative(), 1)] for t in a
    ]
    r = S()
    for perm in permutations(range(len(a))):
        inv = sum(k > l for i, k in enumerate(perm) for l in perm[i + 1 :])
        t = S(1)
        for i, k in enumerate(perm):
            t = t * rows[i][k]
        r += (-1) ** inv * t
    for i, t in enumerate(a):
        for u in a[i + 1 :]:
            r *= (t - u) ** 2
    # det has sign (-1)^M for increasing A, and the opposite for q.
    return r * ((-1) ** len(a) * (-1 if chart == "p" else 1)) / 96


def antiderivative(f):
    assert f[0].contains(0)
    return shift(f, -1).integral()


def polylogs(t, K):
    """z^K Li_k(t) = a + b log(z), for -9 <= k <= 3."""
    v = valuation(t)
    m = valuation(1 - t)
    T = shift(t, -v)
    B = shift(1 - t, -m)
    Lt = T.log()
    a, b = -B.log(), S(-m)
    if v:
        a = shift(shift(a, -1), 1)
    L = {1: (shift(a, K), shift(b, K))}
    D = v + shift(Lt.derivative(), 1)
    for k in (2, 3):
        at0 = arb(k).zeta() if m else arb(0) if v else T[0].polylog(k)
        b = antiderivative(D * b)
        a = at0 + antiderivative(D * a - b)
        L[k] = shift(a, K), shift(b, K)
    coeff = [1]
    inv = B.inv()
    for n in range(10):
        if n:
            coeff = [
                (j + 1) * u + (n - j) * w
                for j, (u, w) in enumerate(zip(coeff + [0], [0] + coeff))
            ]
        h = S()
        for c in reversed(coeff):
            h = h * t + c
        L[-n] = (shift(t * h * inv ** (n + 1), K - (n + 1) * m), S())
    return L, Lt, v


def contour(terms, M, U, V):
    # Collect all crossings after z -> z+m in the two weight factors.
    # U_p is the sum of a_i^p W_i(p) and V_p its log-free derivative.
    # The third component of V is the coefficient of log(z).
    C = defaultdict(S)
    for (p, q, j), c in terms.items():
        b = max(-p, q - 6 * M)
        if b < 0:
            continue
        if j == 0:
            C[p, q, 1] -= c
        elif j == 1:
            C[p, q, 0] += c * (2 * arb.pi() ** 2 / 3)
        else:
            C[p, q, 1] += c * (4 * arb.pi() ** 2 / 3)
        for m in range(1, b + 1):
            C[p + m, q - m, 0] += c * Q((-2, -4, -12)[j], m ** (j + 1))
            if j:
                C[p + m, q - m, 1] += c * Q((0, 2, 4)[j], m**j)
    A = B = S()
    for (p, q, k), c in C.items():
        if k:
            A += c * (V[p][0] * U[q] - U[p] * V[q][0])
            B += c * (V[p][1] * U[q] - U[p] * V[q][1])
        else:
            A += c * U[p] * U[q]
    return A, B


def common(F, t, K):
    """Sum the residues at m>=0 on a common contour."""
    v, u, w = F
    Li, L, m = polylogs(t, K)
    pi2 = arb.pi() ** 2
    A = shift(v[1] - (2 * u[0] + 4 * w[1]) * pi2 / 3, K)
    B = shift(v[0] - 4 * w[0] * pi2 / 3, K)
    D = E = S()
    for k in range(11):
        for c, j in [
            (2 * v[k], 1 - k),
            ((4 - 2 * k) * u[k], 2 - k),
            ((12 - 4 * k) * w[k], 3 - k),
        ]:
            if c:
                a, b = Li[j]
                A += c * a
                if b:
                    D += c * b
        for c, j in [(-2 * u[k], 1 - k), (-4 * w[k], 2 - k)]:
            if c:
                a, b = Li[j]
                B += c * a
                if b:
                    assert m == 0
                    E += c * b
    return A + B * L, D + B * m + E * L


def cell(n, j, chart, order, verbose=False):
    started = monotonic()

    def report(msg):
        if verbose:
            print(n, j, chart, msg, round(monotonic() - started, 2), flush=True)

    ctx.cap = 3 * n + 20
    a = anchors(n, j, chart)
    M = len(a)
    # P = maximal pole of a single weight. K covers rational polylogs.
    vp = [valuation(t) for t in a]
    vd = [
        13 * vp[i] + 11 * sum(valuation(t - u) for k, u in enumerate(a) if k != i)
        for i, t in enumerate(a)
    ]
    P = max(vd)
    K = 10 * max(
        valuation(1 - ratio(t, u)) for i, t in enumerate(a) for u in a[i + 1 :]
    )
    shift_all = 2 * P + K
    ctx.cap = order + shift_all + P + n + 5
    a = anchors(n, j, chart)
    ring = type(a[0])
    terms = mellin.polynomial(a, ring)
    assert min(p for p, q, jj in terms) == -7
    report(f"polynomial ({ctx.cap} Taylor coefficients)")
    indices = range(-7, max(p for p, q, jj in terms) + 1)
    U = defaultdict(S)
    V = defaultdict(lambda: [S(), S()])
    weights = []
    for i, t in enumerate(a):
        d, fn = mellin.weights(a, i, -7, ring)
        inv = shift(shift(d, -vd[i]).inv(), P - vd[i])
        h = S(shift(t, -vp[i])).log()
        w = {}
        for p in indices:
            w[p] = [f * inv for f in fn(p)]
            u = S(w[p][0])
            U[p] += u
            V[p][0] += S(w[p][1]) + u * h
            V[p][1] += u * vp[i]
        weights.append(w)
    ctx.cap = order + shift_all + n + 3
    report("weights")
    u, v = contour({key: S(c) for key, c in terms.items()}, M, U, V)
    A, B = shift(u, K), shift(v, K)
    report("contour")
    for i in range(M - 1):
        H = defaultdict(ring)
        for (p, q, l), c in terms.items():
            for k, f in enumerate(weights[i][p]):
                H[q, l, k] += c * f
        for r in range(i + 1, M):
            F = [[ring() for k in range(11)] for l in range(3)]
            for (q, l, k), val in H.items():
                for h, y in enumerate(weights[r][q]):
                    F[l][k + h] += (-1) ** h * val * y
            a0, b0 = common([[S(u) for u in row] for row in F], S(ratio(a[i], a[r])), K)
            A += a0
            B += b0
            report(f"pair {i} {r}")
    pre = prefactor(list(map(S, a)), chart)
    out = []
    for f in (A, B):
        g = shift(pre * f, -shift_all)
        assert g.prec > order and g[0].contains(0), (g.prec, order, g[0])
        out.append([g[i] for i in range(order + 1)])
    report("done")
    return out


def partial(n, terms, order, log_radius=None):
    l = -arb.pi() / arb(n).sqrt() if log_radius is None else log_radius
    R = l.exp()
    s = arb(0)
    for k in range(order, 0, -1):
        s = (s + (terms[0][k] + (l - arb(1) / k) * terms[1][k]) / k) * R
    return s / arb.pi() ** 4
