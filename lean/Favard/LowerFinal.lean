import Favard.Shell
import Favard.Projection

/-! Uniform dyadic shell lower bounds imply the logarithmic Favard lower bound. -/
noncomputable section
open MeasureTheory
namespace Favard

private theorem log_le_shell_count (n : ℕ) (hn : 2 ≤ n) :
    Real.log n / (2 * Real.log 2) ≤ (Nat.log 2 n : ℝ) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlt : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) n
  have hcount : (1 : ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)).mpr
  calc
    Real.log n ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      (Real.log_lt_log hn' hlt).le
    _ = ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by simp only [Real.log_pow, Nat.cast_add, Nat.cast_one]
    _ ≤ (Nat.log 2 n : ℝ) * (2 * Real.log 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hcount htwo.le]

private theorem shell_count_le_band (n : ℕ)
    (h : ∀ k : ℕ, k < Nat.log 2 n → (1/1600 : ℝ) ≤ shell n k) :
    (Nat.log 2 n : ℝ) / 1600 ≤ (n : ℝ) * ∫ t in (1/2 : ℝ)..1, slopeLength n t := by
  have hi (a b : ℝ) : IntervalIntegrable (slopeLength n) volume a b :=
    (continuous_slopeLength n).intervalIntegrable a b
  have hp (m : ℕ) (hm : m ≤ Nat.log 2 n) :
      (m : ℝ) / 1600 ≤ (n : ℝ) * ∫ t in (1/2 + radius m)..1, slopeLength n t := by
    induction m with
    | zero =>
      rw [show (1/2 : ℝ) + radius 0 = 1 by norm_num [radius]]
      simp
    | succ m ih =>
      have hs := h m hm
      unfold shell at hs
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi _ (1/2 + radius m)) (hi _ 1), mul_add, Nat.cast_succ]
      linarith only [hs, ih (Nat.le_of_succ_le hm)]
  have hrem : 0 ≤ ∫ t in (1/2 : ℝ)..(1/2 + radius (Nat.log 2 n)), slopeLength n t :=
    intervalIntegral.integral_nonneg_of_forall
      (le_add_of_nonneg_right (by unfold radius; positivity)) (fun t => (slopeLength_pos n t).le)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi _ (1/2 + radius (Nat.log 2 n))) (hi _ 1), mul_add]
  exact (hp _ le_rfl).trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hrem))

private theorem weight_one_mul_band_le (n : ℕ) :
    weight 1 * (∫ t in (1/2 : ℝ)..1, slopeLength n t) ≤
      ∫ t in (0 : ℝ)..1, slopeLength n t * weight t := by
  have hc := (continuous_slopeLength n).mul continuous_weight
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ t in (1/2 : ℝ)..1, slopeLength n t * weight t := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul (continuous_slopeLength n)).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
      intro t ht
      change weight 1 * slopeLength n t ≤ slopeLength n t * weight t
      rw [mul_comm (weight 1)]
      apply mul_le_mul_of_nonneg_left _ (slopeLength_pos n t).le
      unfold weight
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2) _) (by norm_num)
    _ ≤ _ := intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl
      (Filter.Eventually.of_forall fun t => (mul_pos (slopeLength_pos n t) (weight_pos t)).le)
      (hc.intervalIntegrable _ _)

theorem lower_of_shells
    (h : ∀ n k : ℕ, k < Nat.log 2 n → (1/1600 : ℝ) ≤ shell n k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * Real.log n / n ≤ favardLength n := by
  have hw := weight_pos 1
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 / Real.pi * weight 1) / (3200 * Real.log 2), by positivity, ?_⟩
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀' hn').mpr
  rw [angular_formula]
  calc
    _ = 4 / Real.pi * weight 1 * (Real.log n / (2 * Real.log 2) / 1600) := by ring
    _ ≤ 4 / Real.pi * weight 1 * ((n : ℝ) * ∫ t in (1/2 : ℝ)..1, slopeLength n t) :=
      mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (log_le_shell_count n hn) (by norm_num)).trans
          (shell_count_le_band n (h n))) (by positivity)
    _ = (n : ℝ) * (4 / Real.pi * (weight 1 * ∫ t in (1/2 : ℝ)..1, slopeLength n t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (weight_one_mul_band_le n) (by positivity)) hn'.le

end Favard
