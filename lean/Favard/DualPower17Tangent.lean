import Favard.DualPower17

namespace Favard.DualPower17

/-- The tangent at one bounds the eighth root on the complete nonnegative axis. -/
theorem eighthRoot_le_tangent {x : ℝ} (hx : 0 ≤ x) :
    x^(1/8:ℝ) ≤ (7+x)/8 := by
  let t := x^(1/8:ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hx _
  have ht8 : t^8 = x := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hpos : 0 ≤ (t-1)^2*(t^6+2*t^5+3*t^4+4*t^3+5*t^2+6*t+7) := by positivity
  have hfactor : (t-1)^2*(t^6+2*t^5+3*t^4+4*t^3+5*t^2+6*t+7) = t^8-8*t+7 := by ring
  rw [hfactor, ht8] at hpos
  change t ≤ (7+x)/8
  linarith only [hpos]

/-- Integer numerator for the tangent majorant at scale 8·C⁴. -/
def tangentNumerator (C r : ℕ) : ℕ := r^3*(7*C+r)

theorem pow25_8_le_tangent {C : ℕ} (hC : 0 < C) (r : ℕ) :
    ((r:ℝ)/C)^(25/8:ℝ) ≤ (tangentNumerator C r:ℝ)/(8*(C:ℝ)^4) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  let x : ℝ := (r:ℝ)/C
  have hx : 0 ≤ x := by positivity
  calc
    x^(25/8:ℝ) = x^3*x^(1/8:ℝ) := by
      rw [show (25/8:ℝ) = ((3:ℕ):ℝ)+1/8 by norm_num,
        Real.rpow_add_of_nonneg hx (by positivity) (by norm_num), Real.rpow_natCast]
    _ ≤ x^3*((7+x)/8) := mul_le_mul_of_nonneg_left (eighthRoot_le_tangent hx) (pow_nonneg hx _)
    _ = (tangentNumerator C r:ℝ)/(8*(C:ℝ)^4) := by
      dsimp [x, tangentNumerator]
      push_cast
      field_simp

/-- A checked weighted coefficient controls one real dual term. -/
theorem weighted_pow25_8_le_tangent {C r w v : ℕ} {x : ℝ}
    (hC : 0 < C) (hx : 0 ≤ x) (hr : x ≤ (r:ℝ)/C)
    (hw : tangentNumerator C r*w ≤ (8*C^3)*v) : (w:ℝ)*x^(25/8:ℝ) ≤ (v:ℝ)/C := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hw' : (tangentNumerator C r:ℝ)*(w:ℝ) ≤ (8*(C:ℝ)^3)*(v:ℝ) := by exact_mod_cast hw
  calc
    (w:ℝ)*x^(25/8:ℝ) ≤ (w:ℝ)*((r:ℝ)/C)^(25/8:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hr (by norm_num)) (by positivity)
    _ ≤ (w:ℝ)*((tangentNumerator C r:ℝ)/(8*(C:ℝ)^4)) :=
      mul_le_mul_of_nonneg_left (pow25_8_le_tangent hC r) (by positivity)
    _ = ((tangentNumerator C r:ℝ)*(w:ℝ))/(8*(C:ℝ)^4) := by ring
    _ ≤ ((8*(C:ℝ)^3)*(v:ℝ))/(8*(C:ℝ)^4) := by gcongr
    _ = (v:ℝ)/C := by field_simp

#print axioms pow25_8_le_tangent
#print axioms weighted_pow25_8_le_tangent

end Favard.DualPower17
