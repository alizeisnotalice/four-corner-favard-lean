"""Match the Lean spline data and covering rows to the original template archive."""
import gzip
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
blob = (root.parent / "computation/results/range_templates.json.gz").read_bytes()
source_hash = hashlib.sha256(blob).hexdigest()
assert source_hash == "841fb8c36f5dd874eedb4fa1be104037e1729e61ac62ef16f44401f11296729a"
rows = json.loads(gzip.decompress(blob))["rows"]
compiled_inputs = set()
pattern = re.compile(r"def rangeRow(\d+) : SplineRow := ⟨(\d+),(\d+),(\d+),0x([0-9a-f]+)⟩")
for p in sorted((root / "Favard/SplineRows").glob("Batch*.lean")):
    src = p.read_text()
    assert source_hash in src, p
    for index, n, a, b, packed in pattern.findall(src):
        index, n, a, b = map(int, (index, n, a, b))
        row = rows[index]
        assert index not in compiled_inputs, index
        assert (n, a, b) == (row["n"], row["a"], row["b"]), index
        value = int(packed, 16)
        for ordinate in row["values"]:
            value, digit = divmod(value, 2**36)
            assert digit == ordinate, index
        assert value == 0, index
        compiled_inputs.add(index)

cover = (root / "Favard/Cover.lean").read_text()
first = cover.split("def firstRows : List Row := [",1)[1].split("def gapOneRows",1)[0]
first_rows = {int(i)-1 for i in re.findall(r"\.continuous (\d+) \d+ \d+ \d+", first)}
assert len(first_rows)==36 and first_rows <= compiled_inputs
print(f"Matched {len(compiled_inputs)} spline records to the archive, including all {len(first_rows)} required first-band records.")
