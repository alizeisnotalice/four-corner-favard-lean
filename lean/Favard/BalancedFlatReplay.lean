import Favard.BalancedRows

/-! The finite recurrence for section 1a, using arrays to avoid recursive
recomputation of individual cells. The last comparison is unrounded. -/

namespace Favard.BalancedRows

open MeasureTheory Filter

/-- A successful replay supplies the two spatial inequalities for the true
operator at every parameter in this cell. -/
theorem replay_sound (r : Row) (h : replay r = true)
    (hR : 0 < r.R) (he : r.R % 2 = 0) (hpp : r.ppm ≤ 1000000) {δ : ℝ}
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b) (hδlo : -(3/2:ℝ) ≤ δ) (hδhi : δ ≤ 3/2) :
    ∀ᵐ x : ℝ, (1-(r.ppm:ℝ)/1000000)*stepProfile r.R (ordinate (witness r false)) x ≤
      flatOperator δ (stepProfile r.R (ordinate (witness r false))) x ∧
      flatOperator δ (stepProfile r.R (ordinate (witness r true))) x ≤
        (1+(r.ppm:ℝ)/1000000)*stepProfile r.R (ordinate (witness r true)) x := by
  rw [replay, Bool.and_eq_true] at h
  exact checked_ae r _ _ hR he hpp ((lowerTest_iff r _).mp h.1)
    ((upperTest_iff r _).mp h.2) hδ hδlo hδhi

end Favard.BalancedRows
