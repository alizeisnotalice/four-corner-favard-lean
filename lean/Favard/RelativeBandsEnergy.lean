import Favard.RelativeBands
import Favard.RelativeFourierBand

/-! Full-line spectral estimates for the symbol increment and its angular derivative. -/
noncomputable section
open MeasureTheory
namespace Favard

/-- The full spectral integral is bounded at the central-band rate. -/
theorem relativeSymbolEnergy_integral_bound (e : Bool) (l : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in a..b, ∫ s, relativeSymbolEnergy e l z s) ≤
      10*relativeBandConstant*((9/16:ℝ)^l * (if e then (4:ℝ)^(2*l) else 1)) := by
  rw [← relativeBandRate_pow]
  refine integral_integral_relativeBandDecay_bound hab relativeBandConstant_pos.le e l
    (relativeSymbolEnergy_integrable_prod e l ha hab hb)
    (fun z s => relativeSymbolEnergy_even e l z s)
    (relativeSymbolEnergy_low_band e l ha hab hb) ?_
  intro q
  simpa only [relativeBandDecay, relativeBandBase, mul_assoc] using
    relativeSymbolEnergy_four_band e l q ha hab hb

/-- The energy and the weighted angular-derivative energy have the same scale bound
when the angular bin is at most one inverse frequency scale wide. -/
theorem relativeSymbolEnergy_weighted_integral_bound (l : ℕ) {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hδ : 0 ≤ δ) (hδscale : δ*(4:ℝ)^l ≤ 1) :
    (∫ z in a..b, ∫ s, relativeSymbolEnergy false l z s) +
      δ^2*(∫ z in a..b, ∫ s, relativeSymbolEnergy true l z s) ≤
      20*relativeBandConstant*(9/16:ℝ)^l := by
  have hval := relativeSymbolEnergy_integral_bound false l ha hab hb
  have hder := relativeSymbolEnergy_integral_bound true l ha hab hb
  simp only [Bool.false_eq_true, ite_false, mul_one] at hval
  simp only [ite_true] at hder
  have hscale : δ^2*(4:ℝ)^(2*l) ≤ 1 := by
    rw [Nat.mul_comm 2 l, pow_mul, ← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg hδ (by positivity)) hδscale 2
  have hconst : 0 ≤ 10*relativeBandConstant*(9/16:ℝ)^l := by
    have := relativeBandConstant_pos
    positivity
  linarith only [hval, mul_le_mul_of_nonneg_left hder (sq_nonneg δ),
    mul_le_mul_of_nonneg_right hscale hconst]

end Favard
