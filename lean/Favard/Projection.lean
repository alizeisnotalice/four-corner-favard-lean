import Favard.Geometry
import Favard.Symmetry
import Favard.Continuity
import Favard.Angles
import Favard.Series
import Favard.Order

/-! The angular integral is the original definition throughout. -/
noncomputable section
open Set MeasureTheory
namespace Favard

theorem continuous_slopeLength (n : ℕ) : Continuous (slopeLength n) := by
  change Continuous ((fun p : ℝ × ℝ => projLength n p.1 p.2) ∘
    (fun t : ℝ => ((1 : ℝ), t)))
  exact (continuous_projLength n).comp (continuous_const.prodMk continuous_id)

theorem continuous_angleLength (n : ℕ) : Continuous (angleLength n) := by
  change Continuous ((fun p : ℝ × ℝ => projLength n p.1 p.2) ∘
    (fun t : ℝ => (Real.cos t, Real.sin t)))
  exact (continuous_projLength n).comp (Real.continuous_cos.prodMk Real.continuous_sin)

theorem continuous_weight : Continuous weight := by
  unfold weight
  exact (continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun x => Or.inl (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity))

theorem weight_pos (t : ℝ) : 0 < weight t := by unfold weight; positivity

theorem projLength_neg_left (n : ℕ) (a b : ℝ) :
    projLength n (-a) b = projLength n a b :=
  projLength_neg_left_of_reflection n (fun _ hx => one_sub_mem_cantor hx) a b

theorem angular_formula (n : ℕ) :
    favardLength n = 4 / Real.pi * ∫ t in (0:ℝ)..1, slopeLength n t * weight t :=
  favardLength_eq_slope n (continuous_projLength n) (projLength_swap n)
    (projLength_neg_left n) (fun _ a b hr => projLength_scale n a b hr)

theorem favardLength_pos (n : ℕ) : 0 < favardLength n := by
  rw [angular_formula]
  have h (t : ℝ) : 0 < slopeLength n t * weight t :=
    mul_pos (slopeLength_pos n t) (weight_pos t)
  exact mul_pos (by positivity) (intervalIntegral.integral_pos zero_lt_one
    ((continuous_slopeLength n).mul continuous_weight).continuousOn
    (fun t _ => (h t).le) ⟨0, left_mem_Icc.mpr zero_le_one, h 0⟩)

theorem favardLength_antitone : Antitone favardLength := by
  intro m n h
  unfold favardLength
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  apply intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_angleLength n).intervalIntegrable _ _)
    ((continuous_angleLength m).intervalIntegrable _ _)
  exact fun θ _ => projLength_antitone (Real.cos θ) (Real.sin θ) h

/-- The limit suffices even for the finitely many small depths in the order theorem. -/
theorem order_of_limitStatement (h : LimitStatement) : OrderStatement :=
  order_of_limit h coefficient_pos (fun n _ => favardLength_pos n)

end Favard
