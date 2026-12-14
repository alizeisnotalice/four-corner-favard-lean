"""Propose packed spatial dual rows for subsequent verification in the Lean kernel."""
import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path

import numpy as np


def pack(values):
    """Write unsigned 32-bit limbs, with the zeroth index least significant."""
    data = b"".join(int(value).to_bytes(4, "little") for value in values)
    return "0x" + data[::-1].hex()


def positive_vector(checker, grid_size, ratios, bands):
    """Return any successful candidate; Lean only needs its entries."""
    power = ratios
    for _ in range(2):
        power = (power * ratios + checker.C - 1) // checker.C
    weights = np.full(grid_size, checker.CAP, dtype=np.int64)
    for iteration in range(checker.STEPS):
        edges = power * np.repeat(weights, 4)
        signed = np.r_[edges[::-1], edges]
        scores = np.zeros_like(weights)
        for left, right, multiplicity in bands:
            segment = signed[4*grid_size+left : 4*grid_size+right+grid_size]
            if right > left:
                windows = np.lib.stride_tricks.sliding_window_view(segment, right-left+1)
                segment = windows.max(axis=1)
            scores += multiplicity * segment
        if int(np.max((scores + 160*weights-1) // (160*weights))) <= 115450:
            return iteration, weights
        divisor = (int(scores.max())+checker.CAP-1) // checker.CAP
        weights = (scores+divisor-1) // divisor
    raise ValueError("No successful finite positive vector")


def render(checker, row, index, archive_hash):
    grid_size, left, right, ordinates = (row[key] for key in ("R", "a", "b", "g"))
    if row["p"] != 2 or grid_size % 32:
        raise ValueError("Expected a square-moment row with 32-cell blocks")
    ratios, bands = checker.extrema(ordinates, grid_size, left, right)
    iteration, weights = positive_vector(checker, grid_size, ratios, bands)
    fields = [str(grid_size), str(grid_size//(len(ordinates)-1)), str(left), str(right),
              pack(ordinates), pack(ratios), pack(weights)]
    lines = ["import Favard.DualRowsData", "",
             f"/-! Source archive SHA-256 {archive_hash}; zero-based row {index}, "
             f"candidate vector iteration {iteration}. -/", "namespace Favard.DualRows",
             f"def row{index} : Template := ⟨{','.join(fields)}⟩",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 1000000000",
             f"theorem row{index}_checked : Checked row{index} := by", "  constructor",
             "  · decide +kernel", "  · decide +kernel"]
    for test, size in [("posTest", grid_size), ("edgeTest", 4*grid_size), ("cellTest", grid_size)]:
        blocks = size//32
        lines.append(f"  · change checkedBlocks ({test} row{index}) {blocks}")
        lines.extend(["    refine ⟨?_, by decide +kernel⟩"] * blocks)
        lines.append("    trivial")
    return "\n".join(lines+["end Favard.DualRows", ""])


def main():
    lean_root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--computation", type=Path, default=lean_root.parent/"computation")
    parser.add_argument("--output", type=Path, default=lean_root/"Favard")
    parser.add_argument("--check", action="store_true", help="Verify generated source without writing it")
    parser.add_argument("rows", type=int, nargs="*", default=[208], help="Zero-based archive indices")
    args = parser.parse_args()
    archive = (args.computation/"results"/"dual_templates.json.gz").read_bytes()
    digest = hashlib.sha256(archive).hexdigest()
    rows = json.loads(gzip.decompress(archive))
    spec = importlib.util.spec_from_file_location("dual_moments", args.computation/"dual_moments.py")
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    for index in args.rows:
        text = render(checker, rows[index], index, digest)
        path = args.output/f"DualRows{index:03d}.lean"
        if args.check:
            if path.read_text() != text:
                raise ValueError(f"Generated source differs from {path}")
        else:
            path.write_text(text)
        print(f"row {index} ({len(text.encode())} bytes) {path}")


if __name__ == "__main__":
    main()
