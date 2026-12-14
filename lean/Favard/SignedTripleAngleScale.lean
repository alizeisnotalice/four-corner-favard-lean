import Favard.SignedTripleChart
import Favard.SignedTripleMultiplicity

/-! Rewrite the near-tiling multiplicity in the angular and exponential
normalizations used in the signed estimate. -/
noncomputable section
open Set
namespace Favard

theorem tilt_to_chartPulseParameter {z : ℝ} (hz : z < 1) :
    tilt (z/(1-z)) = TripleGeometry.chartPulseParameter z := by
  have hsub : 1-z ≠ 0 := by linarith only [hz]
  have h : 1+z/(1-z) = 1/(1-z) := by
    field_simp [hsub]
    ring
  rw [tilt,h]
  unfold TripleGeometry.chartPulseParameter
  field_simp [hsub]
  ring

theorem Z_smallAngle_rpow (k L : ℕ) (hL : 0 < L) {t ε : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) (hp : 2*tilt t*(4:ℝ)^L < 1)
    (hε : 0 ≤ ε) (hLε : 1 ≤ 2*ε*(L:ℝ)) (x : ℝ) :
    Z k t x ≤ 2*(4:ℝ)^(ε*(k:ℝ)) := by
  have hdiv : (((k/L:ℕ):ℝ)*(L:ℝ)) ≤ (k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k L
  have hexp : ((k/L:ℕ):ℝ) ≤ 2*(ε*(k:ℝ)) := by
    calc
      _ ≤ ((k/L:ℕ):ℝ)*(2*ε*(L:ℝ)) := le_mul_of_one_le_right (by positivity) hLε
      _ = (2*ε)*(((k/L:ℕ):ℝ)*(L:ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hdiv (by positivity : 0≤2*ε)).trans_eq (by ring)
  calc
    _ ≤ (2:ℝ)^(k/L+1) := Z_smallAngle_blocks k L hL hl hu hp x
    _ = 2*(2:ℝ)^((k/L:ℕ):ℝ) := by rw [pow_succ,Real.rpow_natCast,mul_comm]
    _ ≤ 2*(2:ℝ)^(2*(ε*(k:ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num)
    _ = 2*(4:ℝ)^(ε*(k:ℝ)) := by rw [Real.rpow_mul (by norm_num),Real.rpow_two]; norm_num

end Favard
