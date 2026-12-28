"""Regression checks for the theta series and the saved degree-five coefficients."""

import csv
from pathlib import Path
import sys
from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "bin"))
import haar_nome as cli


def verify():
    ctx.prec = 512
    ctx.cap = 32
    # In a rational series the second positional argument is the denominator.
    # An inadvertent rescaling here used to change the p-chart coordinates.
    a = cli.nome.anchors(5, 2, "p")
    assert a[0].coeffs()[:6] == [0, 1, 0, 0, 0, -2]
    assert a[1].coeffs()[:6] == [0, 1, 0, 4, -4, 6]
    assert a[3].coeffs()[:6] == [1, 0, 4, -4, 8, -16]

    data = {"p": [[], []], "q": [[], []]}
    with (ROOT / "data/three_bands/haar-nome-5.tsv").open() as fp:
        for row in csv.DictReader(fp, delimiter="\t"):
            u, v = data[row["chart"]]
            assert row["degree"] == "5" and int(row["power"]) == len(u)
            u.append(arb(row["U"]))
            v.append(arb(row["V"]))
    p, q = data["p"], data["q"]
    assert len(p[0]) == 158 and len(q[0]) == 171
    cli.check_leading(5, p, q)
    # Independent angular quadrature. This tolerance tests the implementation.
    target = arb("0.23339587770673357681018675749058")
    for s in ("1.7", "1.8", "1.9"):
        h = arb(s)
        y = cli.nome.partial(5, p, 157, -arb.pi() * h / 5)
        y += cli.nome.partial(5, q, 170, -arb.pi() / h)
        assert abs(y - target) < arb("3e-30")
    print("Verified degree-five anchors, leading logs and three partial sums.")


if __name__ == "__main__":
    verify()
