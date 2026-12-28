"""Compute partial sums and local Taylor coefficients of the Haar volume.

The printed Arb intervals account for arithmetic, not omitted coefficients.
See docs/volumes-haar-series.md for the two charts and the tail bound.
"""

import argparse
import csv
from pathlib import Path
import sys
from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/volumes"))
from haarproof import nome


def chart(n, which, order, verbose):
    total = [[arb(0)] * (order + 1) for _ in range(2)]
    for j in range(n // 2, n):
        if verbose:
            print(f"chart {which}, cell {j}, order {order}", flush=True)
        a, b = nome.cell(n, j, which, order, verbose)
        if which == "q":
            for k in range(order + 1):
                if (k % 2 == 0 or k < 3) and not a[k].contains(0):
                    raise ArithmeticError("Unexpected power in the q chart")
                if (k % 2 == 0 or k < 15) and not b[k].contains(0):
                    raise ArithmeticError("Unexpected log term in the q chart")
        else:
            if not all(c.contains(0) for z in (a, b) for c in z[: 3 * n]):
                raise ArithmeticError("Unexpected low power in the p chart")
        mult = 1 if 2 * j == n - 1 else 2
        for row, vals in zip(total, (a, b)):
            for k, x in enumerate(vals):
                row[k] += mult * x
    return total


def check_leading(n, p, q):
    # Independent angular formulas in docs/volumes-haar-log.md
    C = arb(6799) * arb.pi() ** 2 / 3 - arb(428643783451) / 61471872
    if len(p[1]) > 3 * n and not p[1][3 * n].overlaps(-4096 * n * n * C):
        raise ArithmeticError("First logarithm in p disagrees with the scaling limit")
    if len(q[1]) <= 15:
        return
    nodes = [(arb.pi() * j / (2 * n)).cos() ** 2 for j in range(n + 1)]

    def primitive(x, k):
        return (
            x ** (k + 3) / (k + 3) - 2 * x ** (k + 4) / (k + 4) + x ** (k + 5) / (k + 5)
        )

    d = arb(0)
    for a, b in zip(nodes, nodes[1:]):
        x, y, z = [primitive(a, k) - primitive(b, k) for k in range(3)]
        d += x * z - y * y
    if not q[1][15].overlaps(-(16**15) * arb(102796155) * d / 2):
        raise ArithmeticError("First logarithm in q disagrees with the angular formula")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep the arithmetic checks.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int)
    ap.add_argument(
        "--order", type=int, required=True, help="number of coefficients per chart"
    )
    ap.add_argument("--p-order", type=int, help="override the order of the p chart")
    ap.add_argument("--bits", type=int, help="precision of interval arithmetic in bits")
    ap.add_argument(
        "--split",
        nargs="+",
        help="positive heights H where the charts meet (default sqrt(n))",
    )
    ap.add_argument(
        "--save", type=Path, help="write the coefficient intervals as a TSV file"
    )
    ap.add_argument(
        "--load",
        type=Path,
        help="evaluate saved coefficients instead of recomputing them",
    )
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    n = args.n
    a = args.order if args.p_order is None else args.p_order
    b = args.order
    if n < 2 or min(a, b) < 1:
        ap.error("degree must be at least 2 and orders must be positive")
    ctx.prec = args.bits if args.bits else 256 + 4 * max(a, b) + 12 * n
    if ctx.prec < 128:
        ap.error("at least 128 bits are required")
    hs = [arb(x) for x in args.split] if args.split else [arb(n).sqrt()]
    if not all(x > 0 and x.is_finite() for x in hs):
        ap.error("split heights must be positive and finite")
    if args.load:
        data = {"p": [[], []], "q": [[], []]}
        with args.load.open() as fp:
            for row in csv.DictReader(fp, delimiter="\t"):
                arr = data[row["chart"]]
                if int(row["degree"]) != n or int(row["power"]) != len(arr[0]):
                    ap.error("unexpected degree or power in coefficient file")
                for col, key in zip(arr, ["U", "V"]):
                    val = arb(row[key])
                    if not val.is_finite():
                        ap.error("non-finite interval")
                    col.append(val)
        p, q = data["p"], data["q"]
        if len(p[0]) <= a or len(q[0]) <= b:
            ap.error("insufficient coefficients in file")
    else:
        p = chart(n, "p", a, args.verbose)
        q = chart(n, "q", b, args.verbose)
    check_leading(n, p, q)
    if args.save:
        with args.save.open("w", newline="") as fp:
            writer = csv.writer(fp, delimiter="\t", lineterminator="\n")
            writer.writerow(("degree", "chart", "power", "U", "V"))
            for which, coeff in [("p", p), ("q", q)]:
                for k, (u, v) in enumerate(zip(*coeff)):
                    writer.writerow((n, which, k, u.str(96), v.str(96)))
    print("Partial sums only. Intervals exclude the error from the omitted tail.")
    for h in hs:
        for i, j in dict.fromkeys([(max(1, a - 12), max(1, b - 12)), (a, b)]):
            y = nome.partial(n, p, i, -arb.pi() * h / n) + nome.partial(
                n, q, j, -arb.pi() / h
            )
            print(f"n={n} H={h.str(10)} orders={i},{j} partial={y.str(42)}", flush=True)


if __name__ == "__main__":
    main()
