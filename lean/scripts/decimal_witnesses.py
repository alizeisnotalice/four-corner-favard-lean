"""Generate rational witnesses for the displayed digits. Lean checks every inequality."""
from fractions import Fraction as Q
from math import isqrt

N = 26
SCALE = 10**26
PI_SCALE = 10**55
PI_DEPTH = 41
LOW = "4.90166747677412907822"
HIGH = "4.90166747677412907823"
PL = "3.1415926535897932384626"
PH = "3.1415926535897932384627"


def bounds():
    for i in range(N):
        square = Q(1, 8)**(2*i) / (1 + Q(1, 16)**i/4)**3
        lower = isqrt(int(square * SCALE**2))
        assert Q(lower, SCALE)**2 <= square < Q(lower + 1, SCALE)**2
        yield lower


def pi_witness(upper):
    x = 0
    for _ in range(PI_DEPTH):
        w = (2*PI_SCALE + x)*PI_SCALE
        x = isqrt(w) + int(not upper)
        assert (x*x <= w) if upper else (w <= x*x)
        yield f"{x}/{PI_SCALE}"


def main():
    print("set_option maxHeartbeats 2000000")
    for upper, statement in [(False, f"{PL} < Real.pi"), (True, f"Real.pi < {PH}")]:
        side = "upper" if upper else "lower"
        print(f"\nprivate theorem pi_{side} : {statement} := by")
        print(f"  pi_{side}_bound [")
        print(",\n".join("    "+v for v in pi_witness(upper))+"]")
    values = list(bounds())
    a, b = sum(values), sum(values) + N
    assert Q(LOW)*Q(PH) < 18*Q(a, SCALE)
    assert 18*(Q(b, SCALE)+Q(8,7)*Q(1,8)**N) < Q(HIGH)*Q(PL)
    print(f"""
private theorem partial_bounds :
    ({a} : ℝ) / {SCALE} ≤ ∑ i ∈ Finset.range {N}, coeffTerm i ∧
    (∑ i ∈ Finset.range {N}, coeffTerm i) ≤ ({b} : ℝ) / {SCALE} := by""")
    for i, v in enumerate(values):
        print(f"  have h{i} := termBounds {i} ({v}/{SCALE}) ({v+1}/{SCALE})")
        print("    (by norm_num) (by norm_num)")
    print("  norm_num [Finset.sum_range_succ]")
    print("  constructor")
    for side in [1, 2]:
        print("  · linarith only ["+", ".join(f"h{i}.{side}" for i in range(N))+"]")
    print(f"""
/-- The first twenty digits after the decimal point in the series constant. -/
theorem coefficient_decimal :
    {LOW} < coefficient ∧ coefficient < {HIGH} := by
  have ht := coeffTerm_tail_bound {N}
  have h := partial_bounds
  unfold coefficient
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    linarith only [pi_upper, ht.1, h.1]
  · rw [div_lt_iff₀ Real.pi_pos]
    linarith only [pi_lower, ht.2, h.2]

end Favard""")


if __name__ == "__main__":
    main()
