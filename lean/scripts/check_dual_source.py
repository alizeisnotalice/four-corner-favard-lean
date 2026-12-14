"""Compare archived template metadata and every original ordinate to the generated Lean literals."""
import gzip
import hashlib
import json
from pathlib import Path
import re

from package import reachable_modules

root = Path(__file__).resolve().parents[1]
blob = (root.parent / "computation/results/dual_templates.json.gz").read_bytes()
digest = hashlib.sha256(blob).hexdigest()
assert digest == "7d8423ba2e0046f23e0e4a0066e73c394494d55401b52ab7dc6cd72ca4628947"
rows = json.loads(gzip.decompress(blob))
# The selected third-band rows were extracted from an extended array.
# Its first 598 entries agree with the original template archive. Middle-band
# candidates retain the exact JSON bytes hashed by their generating modules.
third_digest = "ea6eb14861df841471a5e676e5b67d51cbb8b769d38f7bca489d0d06d916b748"
extra = (root.parent / "computation/results/dual_regridded.json.gz").read_bytes()
assert hashlib.sha256(extra).hexdigest() == "381ce33f00c60eb45794ec0654da9622d39efe3844c492220c84d5ee7ec7f73b"
additional = json.loads(gzip.decompress(extra))
seen = []
for p in sorted(reachable_modules()):
    if not re.fullmatch(r"DualRows(?:\d+(?:Packed)?|Shard\d+Data)\.lean", p.name):
        continue
    src = p.read_text()
    match = re.search(
        r"def row(\d+)(?:Packed|Sharded)? : Template := "
        r"⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(0x[0-9a-f]+|packedNat%\[[^\]]+\]),",
        src,
    )
    if not match:
        raise ValueError(str(p))
    idx, grid, stride, lo, hi = map(int,match.groups()[:5])
    if idx < len(rows):
        row = rows[idx]
        assert digest in src or third_digest in src, p
    else:
        candidate = additional[str(idx)]
        if isinstance(candidate, str):
            assert hashlib.sha256(candidate.encode()).hexdigest() in src, p
            row = json.loads(candidate)
        else:
            assert third_digest in src, p
            row = candidate
    field = match.group(6)
    if field.startswith("packedNat%["):
        serialized = b"".join(
            int(piece, 16).to_bytes(4096, "little")
            for piece in re.findall("0x[0-9a-f]+", field)
        )
        packed = int.from_bytes(serialized, "little")
    else:
        packed = int(field, 16)
    raw = packed.to_bytes(4*len(row["g"]), "little")
    knots = [int.from_bytes(raw[i:i+4],"little") for i in range(0,len(raw),4)]
    assert (row["p"],row["R"],row["a"],row["b"])==(2,grid,lo,hi)
    assert grid == stride*(len(knots)-1) and knots == row["g"]
    assert idx not in seen, idx
    seen.append(idx)
assert {208,209}.issubset(seen)
extra_seen = {str(idx) for idx in seen if idx >= len(rows)}
assert extra_seen == set(additional), set(additional) - extra_seen
print(f"Checked metadata and all packed ordinates for {len(seen)} dual rows including "
      f"{len(extra_seen)} regridded rows.")
