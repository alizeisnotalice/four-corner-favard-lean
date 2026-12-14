import gzip
import hashlib
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path


Q = 10**14
DEN = 2**60
OPPONENTS = [-144, -120, -72, 0]


def root_interval(base, exponent):
    target = base**exponent
    low, high = 0, 4*DEN
    while low+1 < high:
        middle = (low+high)//2
        if F(middle, DEN)**192 <= target:
            low = middle
        else:
            high = middle
    return F(low, DEN), F(high, DEN)


def load_inputs(computation):
    results = computation / "results"
    archive = (results / "endpoint_costs.json.gz").read_bytes()
    moments = (results / "lag_bounds.tsv").read_bytes()
    assert hashlib.sha256(archive).hexdigest() == "1d46fddd1e6c4330c0cd7845665027bb1ccb9a52dfa55ca1cc9da7976c8b0a19"
    assert hashlib.sha256(moments).hexdigest() == "29a5f5cc409570729e35627c4d049a734f9931f0be5d4a88ab319f42ebd48994"
    tag, layers = json.loads(gzip.decompress(archive))[0]
    rows = [tuple(map(int, line.split())) for line in moments.decode().splitlines()[1:]]
    assert tag == 6912 and len(layers) == 6 and len(rows) == 27
    return layers, rows


def law_record(h, logbox):
    a, A = root_interval(F(1, 2), h)
    b, B = root_interval(F(3, 2), h)
    p_low = logbox((a+2+b)/4)[0]
    p_high = logbox((A+2+B)/4)[1]
    tau_high = (2*A*A+4+2*B*B)/(a+2+b)**2
    d_low = -logbox(tau_high)[1]/2
    law = ((Q*(1+p_low)).__floor__()-1,
           (Q*(1+p_high)).__ceil__()+1,
           (Q*d_low).__floor__()-1)
    box = f"⟨⟨({a.numerator}/{a.denominator}),({A.numerator}/{A.denominator})⟩," \
          f"⟨({b.numerator}/{b.denominator}),({B.numerator}/{B.denominator})⟩⟩"
    return law, box


def render(computation, layers, rows):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(computation.resolve()))
    from audit_short_costs import logbox

    out = ["import Favard.LaggedScheduleCheck", "", "namespace Favard.LaggedSchedule",
           "open BalancedSchedule", "", "set_option maxRecDepth 12000", "set_option maxHeartbeats 0", ""]
    grid = [law_record(i, logbox) for i in range(193)]
    opp = [law_record(i, logbox) for i in OPPONENTS]
    for name, values in [("lawGrid", grid), ("opponents", opp)]:
        out.append(f"def {name} : Array Law := #[" + ",\n".join(
            f"⟨{low},{high},{decay}⟩" for (low, high, decay), _ in values) + "]")
        out.append(f"def {name}Boxes : Array DelayedLawBox := #[" + ",\n".join(
            box for _, box in values) + "]\n")
    growth = [[rho for _, label, _, rho in rows if label == h] for h in OPPONENTS]
    def log_upper(value):
        exponent = 0
        while value > 2:
            value /= 2
            exponent += 1
        return logbox(value)[1] + exponent*logbox(F(2))[1]

    logs = [[(Q*log_upper(F(rho, 10**6))).__ceil__()+1 for rho in row] for row in growth]
    for name, values in [("momentMillionths", growth), ("momentLogs", logs)]:
        out.append(f"def {name} : Array (Array Nat) := #[" + ",\n".join(
            "#[" + ",".join(map(str, row)) + "]" for row in values) + "]\n")
    for index, (left, right, policies, stages, total) in enumerate(layers):
        assert [row[0] for row in policies] == OPPONENTS
        assert [row[0] for row in stages] == list(range(193))
        assert all(a <= 0 and b <= 0 for _, a, b in policies)
        out.append(f"def layer{index} : Layer := ⟨{left},{right},#[" + ",".join(
            f"({-a},{-b})" for _, a, b in policies) + "],[" + ",\n".join(
            f"⟨{OPPONENTS.index(h)},{OPPONENTS.index(k)},{s},{y}⟩" for _, h, k, s, y in stages) + f"],{total}⟩\n")
    out.append("def layerData (i : Fin 6) : Layer := ![layer0,layer1,layer2,layer3,layer4,layer5] i")
    out.append("\nend Favard.LaggedSchedule\n")
    return "\n".join(out)


def check_extraction(path, layers, rows):
    source = path.read_text()
    normalized = []
    for match in re.finditer(r"def layer\d+ : Layer := ⟨(\d+),(\d+),#\[(.*?)\],\[(.*?)\],(\d+)⟩", source, re.S):
        left, right, policy_text, stage_text, total = match.groups()
        policies = [[OPPONENTS[i], -int(a), -int(b)] for i, (a,b) in enumerate(re.findall(r"\((\d+),(\d+)\)", policy_text))]
        stages = [[i, OPPONENTS[int(h)], OPPONENTS[int(k)], int(s), int(y)] for i, (h,k,s,y) in enumerate(
            re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", stage_text))]
        normalized.append([int(left), int(right), policies, stages, int(total)])
    assert normalized == layers
    growth_table = source.split("def momentMillionths", 1)[1].split("def momentLogs", 1)[0]
    growth = [list(map(int, row.split(","))) for row in re.findall(r"#\[([\d,]+)\]", growth_table)]
    recovered = [(6912,h,r,rho) for h, block in zip(OPPONENTS[:3], growth, strict=True)
                 for r, rho in enumerate(block, 4)]
    assert sorted(recovered) == sorted(rows)
    print("Verified source equality", len(layers), "layers", sum(len(l[3]) for l in layers), "stages", len(rows), "moment rows")
    print("Data SHA-256", hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    source_root, output = map(Path, sys.argv[1:3])
    layers, rows = load_inputs(source_root)
    if "--write" in sys.argv[3:]:
        output.write_text(render(source_root, layers, rows))
    check_extraction(output, layers, rows)
