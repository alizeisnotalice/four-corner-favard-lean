"""Replay the twelve first-gap positive moment certificates from the Lean tables."""
from functools import cache
from itertools import product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
UNIT = 1_000_000
SELECTED_ORDERS = {-72: (6, 9, 12), -120: (4, 6, 8, 12), -144: (4, 5, 7, 11, 12)}


def read_tree(line):
    tokens = iter(re.findall(r"\.branch|\.leaf|0x[0-9a-f]+|[0-9]+", line))

    def parse():
        kind = next(tokens)
        if kind == ".branch":
            return parse(), parse()
        assert kind == ".leaf"
        return int(next(tokens), 0)

    tree = parse()
    assert next(tokens, None) is None
    return tree


def get(tree, index):
    while isinstance(tree, tuple):
        tree = tree[index % 2]
        index //= 2
    return tree


def unpack(tree, count):
    return tuple((get(tree, i // 64) >> (32 * (i % 64))) & 0xffffffff for i in range(count))


def read_envelope(h, grid, mesh, low, high, expected):
    source = (ROOT / f"Favard/LaggedCoarsePositiveEnv{-h}.lean").read_text()
    line, ordinates, ratios = source[source.index(f"def env{-h} : Envelope") :].splitlines()[:3]
    equal, single, opposite, zero = map(int, re.search(
        r"⟨⟨(\d+),(\d+),(\d+),(\d+)⟩", line
    ).groups())
    knots = read_tree(ordinates)
    assert [get(knots, i) for i in range(mesh + 1)] == expected["knots"]
    assert get(knots, mesh + 1) == 0
    ratios = unpack(read_tree(ratios), 4 * grid)
    assert max(ratios) == expected["ratio_max"]

    bands = []
    for i, j in product(range(-1, 2), repeat=2):
        weight = zero if i == j == 0 else equal if i == j else single if i*j == 0 else opposite
        left, right = sorted(3*grid*j + (i-j)*u for u in (low, high))
        bands.append((weight, left, right))

    @cache
    def knot(vertex):
        n = abs(vertex)
        if n > 4 * grid:
            return 0
        spacing = 4 * grid // mesh
        index, remainder = divmod(n, spacing)
        return (spacing-remainder)*get(knots, index) + remainder*get(knots, index+1)

    for vertex in range(4*grid + 1):
        lower_ratio = min(ratios[max(0, vertex-1)], ratios[min(vertex, 4*grid-1)])
        image = 4 * sum(weight * max(knot(4*(vertex+s)) for s in range(lo, hi+1))
                        for weight, lo, hi in bands)
        assert image <= lower_ratio*knot(vertex), (h, vertex)
    return ratios, bands


def replay_row(h, order, expected, grid, ratios, bands):
    name = f"row{-h}Order{order}"
    source = (ROOT / f"Favard/LaggedCoarsePositiveRow{-h}Order{order}.lean").read_text()
    line, packed = source[source.index(f"def {name} : Witness") :].splitlines()[:2]
    exponent, limit = map(int, re.search(r"Witness := ⟨env[0-9]+, (\d+), (\d+),", line).groups())
    assert exponent == order-1 and limit == expected["limit"], (h, order)
    weights = unpack(read_tree(packed), grid)
    coefficients = [weights[i//4] * ratio**exponent for i, ratio in enumerate(ratios)]
    full = coefficients[::-1] + coefficients
    for j, weight in enumerate(weights):
        assert weight > 0, (h, order, j)
        image = sum(p * max(full[4*grid+j-hi : 4*grid+j-lo+1]) for p, lo, hi in bands)
        assert image <= limit*UNIT**exponent*weight, (h, order, j)


def main():
    data = json.loads((ROOT / "scripts/lagged_positive_provenance.json").read_text())
    grid, mesh, low, high = (data[key] for key in ("R", "M", "low", "high"))
    assert (grid, mesh, low, high) == (3072, 48, 2303, 2305)
    for h, orders in SELECTED_ORDERS.items():
        envelope = data["laws"][str(h)]
        ratios, bands = read_envelope(h, grid, mesh, low, high, envelope)
        for order in orders:
            replay_row(h, order, envelope["rows"][str(order)], grid, ratios, bands)
        print(f"{h}: {4*grid+1} envelope vertices and {len(orders)*grid} adjoint cells checked")


if __name__ == "__main__":
    main()
