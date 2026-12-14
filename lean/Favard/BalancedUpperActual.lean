import Favard.BalancedUpperFinal
import Favard.BalancedHistoryMassCeil

/-! The checked negative-index tests with the original normalized tilted law. -/
namespace Favard.BalancedRows

open Set Favard.BalancedSchedule
open scoped BigOperators

noncomputable section

theorem tiltTransfer_eq_upperOperator (u : ℝ) (h : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    tiltTransfer u h f x = upperOperator (tiltMass h) u f x := by
  simp only [tiltTransfer, upperOperator, tiltShift, Finset.mul_sum,
    Favard.transferStep, Favard.BalancedRows.transferStep, mul_assoc, add_assoc]

theorem actualUpper144 {δ : ℝ} (hδ : δ ∈ Icc 0 (19/92160)) (x : ℝ) :
    tiltTransfer (3/2-δ) (-144) (operatorProfile row144) x ≤
      Real.exp (29/100) * operatorProfile row144 x := by
  rw [tiltTransfer_eq_upperOperator]
  exact upper144_physical _ (massCeilings_sound mass144_checked) hδ x

theorem actualUpper120 {δ : ℝ} (hδ : δ ∈ Icc 0 (19/92160)) (x : ℝ) :
    tiltTransfer (3/2-δ) (-120) (operatorProfile row120) x ≤
      Real.exp (6/25) * operatorProfile row120 x := by
  rw [tiltTransfer_eq_upperOperator]
  exact upper120_physical _ (massCeilings_sound mass120_checked) hδ x

theorem actualUpper72 {δ : ℝ} (hδ : δ ∈ Icc 0 (19/92160)) (x : ℝ) :
    tiltTransfer (3/2-δ) (-72) (operatorProfile row72) x ≤
      Real.exp (3/20) * operatorProfile row72 x := by
  rw [tiltTransfer_eq_upperOperator]
  exact upper72_physical _ (massCeilings_sound mass72_checked) hδ x

end

end Favard.BalancedRows

#print axioms Favard.BalancedRows.actualUpper144
#print axioms Favard.BalancedRows.actualUpper120
#print axioms Favard.BalancedRows.actualUpper72
