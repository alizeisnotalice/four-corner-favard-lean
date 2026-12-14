import Favard.Shell
import Favard.Energy
import Favard.Projection

/-! A lower bound for every full dyadic shell from its integrated second moment. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- The tangent inequality for the reciprocal, cleared of denominators. -/
private theorem tangent_energy_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (D : ℝ) :
    2 * D - energy n t ≤ D ^ 2 * slopeLength n t := by
  have hE : 0 < energy n t := zero_lt_one.trans_le (energy_ge_one n t)
  have hL : 1 ≤ slopeLength n t * energy n t :=
    (le_add_of_nonneg_right ht).trans ((div_le_iff₀ hE).mp (slopeLength_lower_energy n ht))
  apply (mul_le_mul_iff_left₀ hE).mp
  linarith only [sq_nonneg (D - energy n t), mul_le_mul_of_nonneg_left hL (sq_nonneg D)]

/-- A shell of radius at least `1/n` contributes a fixed amount after scaling by `n`. -/
theorem shell_lower_of_energy
    (hi : ∀ n : ℕ, IntervalIntegrable (energy n) volume (1/2 : ℝ) 1)
    (he : ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1/2 →
      (∫ t in (1/2+a/2)..(1/2+a), energy n t) ≤ a / 2 + 392 * n * a^2)
    (n k : ℕ) (hk : k < Nat.log 2 n) : (1/1600 : ℝ) ≤ shell n k := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hk
  let a := radius k
  have ha : 0 < a := by unfold a radius; positivity
  have ha' : a ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have hna : 1 ≤ (n : ℝ) * a := by
    have hp : (2 : ℝ) ^ (k+1) ≤ n := by
      exact_mod_cast Nat.pow_le_of_le_log (b := 2) (x := k+1) hn hk
    unfold a radius
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact hp
  let D := 800 * (n : ℝ) * a
  have hD : 0 < D := by unfold D; linarith
  have hab : 1/2 + a/2 ≤ 1/2 + a := by linarith
  have hi' : IntervalIntegrable (energy n) volume (1/2 + a/2) (1/2 + a) := by
    apply (hi n).mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hbound : (∫ t in (1/2+a/2)..(1/2+a), energy n t) ≤ a/2 * D := by
    unfold D
    linarith only [he n a ha ha', mul_le_mul_of_nonneg_right hna ha.le, ha]
  have hcomp : (∫ t in (1/2+a/2)..(1/2+a), 2 * D - energy n t) ≤
      ∫ t in (1/2+a/2)..(1/2+a), D^2 * slopeLength n t := by
    apply intervalIntegral.integral_mono_on hab (intervalIntegrable_const.sub hi')
      (((continuous_slopeLength n).intervalIntegrable _ _).const_mul _)
    intro t ht
    exact tangent_energy_le n (by linarith [ht.1]) D
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi',
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hcomp
  have hmain : a/2 * D ≤ D^2 * ∫ t in (1/2+a/2)..(1/2+a), slopeLength n t := by
    linarith only [hcomp, hbound]
  have hr : radius (k+1) = a/2 := by unfold a radius; rw [pow_succ]; ring
  rw [shell, hr]
  change 1/1600 ≤ (n : ℝ) * ∫ t in (1/2+a/2)..(1/2+a), slopeLength n t
  apply (mul_le_mul_iff_right₀ (mul_pos ha hD)).mp
  unfold D at hmain ⊢
  linarith only [hmain]

end Favard
