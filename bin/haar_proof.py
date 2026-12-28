"""Reproduce the exact Haar volume formulas and check the coefficient table.

Run from the repository with
    uv run --with python-flint==0.9.0 python bin/haar_proof.py 2 3 4 --digits 100
"""

import argparse
import csv
from pathlib import Path
import re
import sys
from time import monotonic

from flint import arb, ctx, fmpq as Q

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/volumes"))
from haarproof import (
    commutator,
    evaluate,
    formula,
    four,
    four_value,
    level2,
    level3,
    level8,
    mellin,
    words,
)

TABLE = ROOT / "data/three_bands/haar-constants.tsv"


def table(n):
    rows = {}
    with TABLE.open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            if int(r["degree"]) == n:
                assert r["product"] not in rows
                rows[r["product"]] = Q(r["coefficient"])
    if not rows:
        raise ValueError(f"No coefficients for degree {n}")
    return rows


def classical(rows, digits):
    ctx.dps = digits + 60
    v = {
        "l": arb(2).log(),
        "m": arb(3).log(),
        "Z": arb(3).zeta(),
        "p": arb.pi() ** 2,
        "1": arb(1),
    }
    r = arb(2).sqrt()
    v.update({"r": r, "h": (1 + r).log(), "G": arb.const_catalan(), "pi": arb.pi()})
    arguments = {"a": r - 1, "b": r / 2, "c": 1 - r / 2, "d": (r - 1) ** 2, "f": 2 - r}
    total = arb(0)
    for t, c in rows.items():
        y = arb(c)
        for token in t.split("*"):
            if token not in v:
                m = re.fullmatch(r"Li([234])\(([0-9]+/[0-9]+|[abcdf])\)", token)
                if not m:
                    raise ValueError(token)
                x = arguments[m[2]] if m[2] in arguments else arb(Q(m[2]))
                v[token] = x.polylog(int(m[1]))
            y *= v[token]
        total += y
    return total / arb.pi() ** 4


def cell(case):
    start = monotonic()
    data = mellin.calc(case)
    r = formula.reduce_result(data)
    h = words.expand(data[0], r)
    res = words.integrate(h, verify=True)
    print(f"cell {case}, {len(res)} words, {monotonic() - start:.2f} s", flush=True)
    return res


def proof(n, digits):
    start = monotonic()
    if n == 2:
        w = words.combine([(2, cell("2"))])
        v = level2.reduce_level_two(w, verbose=True)
    elif n == 3:
        w = words.combine([(2, cell("3r")), (1, cell("3m"))])
        v = level3.reduce_level_three(w, verbose=True)
    else:
        cells = []
        for case in ("4r", "4m"):
            cells.append(four.full_cell(case, verbose=True))
            print(case, len(cells[-1]), "real words", flush=True)
        w = four.combine(*cells)
        commutator.check_degree_four(w)
        v = level8.reduce_level_four(w, verbose=True)
    if v != table(n):
        raise ArithmeticError("Coefficient mismatch")
    print(
        f"n={n}: {len(w)} words, {len(v)} exact coefficients checked in {monotonic() - start:.2f} s",
        flush=True,
    )
    a = classical(v, digits)
    if n == 4:
        b, _ = four_value.value(w, digits)
    else:
        b = sum(evaluate.values(w, digits).values()) / arb.pi() ** 4
    if not a.overlaps(b) or max(a.rad(), b.rad()) >= arb(10) ** (-digits):
        raise ArithmeticError(f"Insufficient agreement: {a} versus {b}")
    print(f"P1({n}) via words  = {b.str(digits + 2)}")
    print(f"P1({n}) via Li     = {a.str(digits + 2)}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all exact checks are enabled.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int, nargs="*", help="degrees 2, 3 or 4 (default all)")
    p.add_argument("--digits", type=int, default=80)
    p.add_argument(
        "--values-only",
        action="store_true",
        help="only evaluate the closed forms with Arb",
    )
    args = p.parse_args()
    if args.digits < 10:
        p.error("at least 10 digits are required")
    for n in args.n or [2, 3, 4]:
        if n not in (2, 3, 4):
            p.error("supported degrees are 2, 3 and 4")
        if args.values_only:
            val = classical(table(n), args.digits)
            print(f"P1({n}) = {val.str(args.digits + 2)}")
            if n == 2:
                print(f"P2(2) = {(1 - val).str(args.digits + 2)}")
        else:
            proof(n, args.digits)


if __name__ == "__main__":
    main()
