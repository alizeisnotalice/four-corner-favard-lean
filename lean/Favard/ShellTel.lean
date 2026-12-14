import Favard.Shell

noncomputable section
open Set
namespace Favard

private theorem radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius
  positivity

private theorem radius_succ (k : ℕ) : radius (k + 1) = radius k * (1 / 2) := by
  simp only [radius, pow_succ (1 / 2 : ℝ) (k + 1)]

theorem shell_nonneg (hp : ∀ n t, 0 < slopeLength n t) (n k : ℕ) :
    0 ≤ shell n k := by
  have horder : (1 / 2 : ℝ) + radius (k + 1) ≤ 1 / 2 + radius k := by
    rw [radius_succ]
    linarith [radius_pos k]
  exact mul_nonneg (Nat.cast_nonneg n)
    (intervalIntegral.integral_nonneg_of_forall horder fun t => (hp n t).le)

private theorem shell_sum (hc : ∀ n, Continuous (slopeLength n)) (n m : ℕ) :
    (∑ k ∈ Finset.range m, shell n k) =
      (n : ℝ) * ∫ t in (1 / 2 + radius m)..1, slopeLength n t := by
  induction m with
  | zero =>
      have h : (1 / 2 : ℝ) + radius 0 = 1 := by norm_num [radius]
      rw [h]
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, shell, ← mul_add, add_comm]
      rw [intervalIntegral.integral_add_adjacent_intervals
        ((hc n).intervalIntegrable _ _) ((hc n).intervalIntegrable _ _)]

theorem shell_remainder (hc : ∀ n, Continuous (slopeLength n))
    (hp : ∀ n t, 0 < slopeLength n t)
    (hle : ∀ n, ∀ t : ℝ, 0 ≤ t → slopeLength n t ≤ 1 + t) (n : ℕ) :
    |(n : ℝ) * band n (fun _ => 1) - ∑ k ∈ Finset.range (Nat.log 2 n), shell n k| ≤ 2 := by
  let r := radius (Nat.log 2 n)
  have hr : 0 < r := radius_pos _
  have hrle : r ≤ 1 / 2 := by
    unfold r radius
    rw [pow_succ]
    have hp : (1 / 2 : ℝ) ^ Nat.log 2 n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have horder : (1 / 2 : ℝ) ≤ 1 / 2 + r := by linarith
  have hband : band n (fun _ => 1) = ∫ t in (1 / 2 : ℝ)..1, slopeLength n t := by
    simp [band]
  have hsplit :
      (∫ t in (1 / 2 : ℝ)..(1 / 2 + r), slopeLength n t) +
        (∫ t in (1 / 2 + r)..1, slopeLength n t) =
        ∫ t in (1 / 2 : ℝ)..1, slopeLength n t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hc n).intervalIntegrable _ _) ((hc n).intervalIntegrable _ _)
  have hint_nonneg : 0 ≤ ∫ t in (1 / 2 : ℝ)..(1 / 2 + r), slopeLength n t :=
    intervalIntegral.integral_nonneg_of_forall horder fun t => (hp n t).le
  have hint_le : (∫ t in (1 / 2 : ℝ)..(1 / 2 + r), slopeLength n t) ≤ 2 * r := by
    calc
      _ ≤ ∫ _ in (1 / 2 : ℝ)..(1 / 2 + r), (2 : ℝ) := by
        apply intervalIntegral.integral_mono_on horder ((hc n).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        exact (hle n t (by linarith [ht.1])).trans (by linarith [ht.2])
      _ = 2 * r := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hn : (n : ℝ) * r ≤ 1 := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    calc
      _ ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) * r := mul_le_mul_of_nonneg_right hlt.le hr.le
      _ = 1 := by
        simp only [r, radius, div_pow, one_pow]
        field_simp
  rw [shell_sum hc, hband, ← hsplit, mul_add, add_sub_cancel_right,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hint_nonneg)]
  calc
    _ ≤ (n : ℝ) * (2 * r) := mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg n)
    _ = 2 * ((n : ℝ) * r) := by ring
    _ ≤ 2 := by linarith

end Favard
