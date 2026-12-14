import Favard.Series
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

open Filter Topology
namespace Favard

/-- Express the normalized limit in the standard asymptotic equivalence notation. -/
theorem equivalent_of_limit (h : LimitStatement) :
    Asymptotics.IsEquivalent atTop favardLength
      (fun n : ℕ => coefficient * Real.log n / n) := by
  unfold LimitStatement at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hdiv := h.div_const coefficient
  rw [div_self coefficient_pos.ne'] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun n => ?_)
  change (n : ℝ) * favardLength n / Real.log n / coefficient =
    favardLength n / (coefficient * Real.log n / n)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Favard
