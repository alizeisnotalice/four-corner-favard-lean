"""Check the exact integer witnesses for the first-gap fifth moment."""
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
UNIT = 1_000_000


def unpack(literal, count):
    data = int(literal, 16).to_bytes(4 * count, "little")
    return tuple(int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data), 4))


def replay(row):
    source = (ROOT / row["proof_source"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == row["proof_source_sha256"]
    text = source.decode()
    grid, step, low, high, knots = re.search(
        r"def cell\d+ : Template := ⟨(\d+), (\d+), (\d+), (\d+), (0x[0-9a-f]+),",
        text,
    ).groups()
    grid, step, low, high = map(int, (grid, step, low, high))
    assert (grid, step, low, high) == tuple(row[k] for k in ("R", "D", "a", "b"))
    ordinates = unpack(knots, grid // step + 1)
    assert list(ordinates) == row["knots"]
    assert hashlib.sha256(
        int(knots, 16).to_bytes(4 * len(ordinates), "big")
    ).hexdigest() == row["ordinates_sha256"]

    def packets(name, count):
        line = next(s for s in text.splitlines() if s.startswith(f"def cell{low}{name} "))
        values = tuple(v for literal in re.findall("0x[0-9a-f]+", line) for v in unpack(literal, 256))
        assert len(values) == count
        return values

    ratios = packets("Ratios", 4 * grid)
    weights = packets("Weights", grid)

    def reflected(index):
        return index if index >= 0 else -index - 1

    @lru_cache(maxsize=None)
    def knot(index):
        index = abs(index)
        if index >= grid:
            return 0
        cell, local = divmod(index, step)
        return (step - local) * ordinates[cell] + local * ordinates[cell + 1]

    def numerator(index):
        cell, local = divmod(index, 4)
        return (4 - local) * knot(cell) + local * knot(cell + 1)

    endpoint_digits = [(0, u, 3 * grid - u, 3 * grid) for u in (low, high)]
    bands = [
        tuple(sorted(d[i] - d[j] for d in endpoint_digits))
        for i, j in product(range(4), repeat=2)
    ]

    @lru_cache(maxsize=None)
    def denominator(index):
        return sum(min(knot(index + shift) for shift in range(lo, hi + 1)) for lo, hi in bands)

    def weight(index):
        index = reflected(index)
        return weights[index] if index < grid else 1

    @lru_cache(maxsize=None)
    def coefficient(index):
        return weight(index // 4) * ratios[reflected(index)] ** 6

    assert all(knot(i) > 0 and weight(i) > 0 for i in range(grid))
    for edge in range(-4 * grid, 4 * grid):
        proposal = ratios[reflected(edge)]
        for endpoint in (edge, edge + 1):
            assert UNIT * numerator(endpoint) <= proposal * denominator(endpoint), (low, edge)
    for cell in range(-grid, grid):
        upper = sum(
            max(coefficient(cell - shift) for shift in range(lo, hi + 1))
            for lo, hi in bands
        )
        assert 10 * upper <= 23 * 16 * UNIT**6 * weight(cell), (low, cell)
    print(f"Cell {low}: {8 * grid} signed edges and {2 * grid} adjoint cells checked")
    return Fraction(low, 3 * grid), Fraction(high, 3 * grid)


def main():
    metadata = json.loads((ROOT / "scripts/lagged_inverse_provenance.json").read_bytes())
    intervals = sorted(replay(row) for row in metadata["rows"])
    assert intervals[0][1] == intervals[1][0]
    left, right = map(Fraction, metadata["enlarged_z_window"])
    assert intervals[0][0] <= left <= right <= intervals[1][1]


if __name__ == "__main__":
    main()
