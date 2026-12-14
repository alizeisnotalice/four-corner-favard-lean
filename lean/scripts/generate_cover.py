"""Regenerate the Lean integer row lists from the four original certificate files.

Run from the Lean project root:
    python3 -B scripts/generate_cover.py /path/to/computation/results [--check]
No witness code is loaded. Lean checks the generated integer comparisons.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from pathlib import Path

parser = ArgumentParser(description=__doc__)
parser.add_argument("results", type=Path)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
target = Path(__file__).resolve().parents[1] / "Favard" / "Cover.lean"
source = target.read_text()
marker = "-- BEGIN GENERATED ROWS\n"
start = source.index(marker) + len(marker)
end = source.index("-- END GENERATED ROWS", start)
text = ["-- File hashes (SHA-256) before extracting the integer columns."]
groups = {k: [] for k in ("first", "gapOne", "middle", "gapTwo", "third",
                           "gapThree", "flatOuter", "flatInner")}


def read(name):
    raw = (args.results / name).read_bytes()
    text.append(f"-- {name} {sha256(raw).hexdigest()}")
    if name.endswith(".gz"):
        return json.loads(gzip.decompress(raw))
    return [tuple(map(int, row.split())) for row in raw.splitlines()[1:]]


def put(group, left, right, kind, *values):
    if not all(type(n) is int and n >= 0 for n in values):
        raise ValueError("Expected nonnegative integer data")
    if group is None:
        group = ("first" if left < Q(118511, 92160) else
                 "middle" if left < Q(6899, 4608) else "third")
    groups[group].append((left, right, f".{kind} " + " ".join(map(str, values))))


for i, t in enumerate(read("range_templates.json.gz")["rows"], 1):
    n, a, b = t["n"], t["a"], t["b"]
    put(None, Q(a, 12*n), Q(b, 12*n), "continuous", i, n, a, b)
for i, t in enumerate(read("dual_templates.json.gz"), 1):
    p, R, a, b = t["p"], t["R"], t["a"], t["b"]
    if p == 2:
        put(None, Q(a, R), Q(b, R), "dual", i, p, R, a, b)
for i, (gap, p, R, a, _, _, rho) in enumerate(read("refined_moments.tsv"), 1):
    name = {1: "gapOne", 2: "gapTwo", 3: "gapThree"}[gap]
    put(name, Q(a, R), Q(a+1, R), "refined", i, gap, p, R, a, rho)
for i, (R, a, b, eps, _, _, _) in enumerate(read("flat_cover.tsv"), 1):
    name = {330: "flatInner", 1800: "flatOuter"}[eps]
    put(name, Q(3, 2)-Q(b, R), Q(3, 2)-Q(a, R), "flat", i, R, a, b, eps)

for name, rows in groups.items():
    rows.sort()
    print(name, len(rows), rows[0][0], max(r[1] for r in rows))
    text.append(f"\ndef {name}Rows : List Row := [")
    text.append(",\n".join("  " + row[2] for row in rows) + "]")
result = source[:start] + "\n".join(text) + "\n" + source[end:]
if args.check:
    if source != result:
        raise SystemExit("Generated row block differs")
else:
    target.write_text(result)
