import Favard.Band
import Favard.Geometry

/-! Uniform estimates for folding. The only asymptotic input used in these
bounds is concentration tested against the constant function one. -/

noncomputable section
open Filter Set MeasureTheory
namespace Favard

private theorem abs_weight_le_one (x : ℝ) : |weight x| ≤ 1 := by
  unfold weight
  rw [abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by norm_num)

private theorem direct_bound (l : ℕ) (t : ℝ) (_ : t ∈ Icc (1 / 2 : ℝ) 1) :
    |directWeight l t| ≤ 1 :=
  abs_weight_le_one _

private theorem reflected_bound (l : ℕ) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    |reflectedWeight l t| ≤ 1 := by
  have hd : 1 ≤ 8 * t ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1 3
    linarith
  unfold reflectedWeight
  rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ 8 * t ^ 3)]
  exact (div_le_one (by linarith)).mpr ((abs_weight_le_one _).trans hd)

private theorem segment_bound (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, |f t| ≤ 1) :
    |∫ t in a..b, slopeLength n t * f t| ≤ 2 * (b - a) := by
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hab]
  intro t ht
  have h₀ := ha.trans ht.1.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (slopeLength_pos n t)]
  exact (mul_le_of_le_one_right (slopeLength_pos n t).le (hf t ⟨ht.1.le, ht.2⟩)).trans
    ((slopeLength_le n h₀).trans (by linarith [ht.2]))

private theorem unit_band_bound (n : ℕ) {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (1 / 2 : ℝ) 1, |f t| ≤ 1) :
    |band n f| ≤ 1 := by
  exact (segment_bound n (by norm_num) (by norm_num) le_rfl hf).trans (by norm_num)

private theorem abs_band_le_band_one (n : ℕ) (hc : Continuous (slopeLength n))
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (1 / 2 : ℝ) 1, |f t| ≤ 1) :
    |band n f| ≤ band n (fun _ => 1) := by
  unfold band
  simp only [mul_one, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (hc.intervalIntegrable _ _)
  apply Eventually.of_forall
  intro t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (slopeLength_pos n t)]
  exact mul_le_of_le_one_right (slopeLength_pos n t).le (hf t ⟨ht.1.le, ht.2⟩)

private theorem remainder_bound (n : ℕ) :
    |foldRemainder n| ≤ 24 * (1 / 4 : ℝ) ^ n := by
  have hi := segment_bound n (a := 0) (b := (1/4:ℝ)^n) le_rfl (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (f := weight) (fun t _ => abs_weight_le_one t)
  rw [sub_zero] at hi
  have hp : 4 / Real.pi ≤ 12 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  rw [foldRemainder, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi)]
  exact (mul_le_mul hp hi (abs_nonneg _) (by norm_num)).trans (by ring_nf; exact le_rfl)

private theorem eventual_band_estimate (h : Concentration) (hc : ∀ n, Continuous (slopeLength n)) :
    ∃ M : ℕ, ∀ n m : ℕ, M ≤ m → m ≤ n → n ≤ 4 * m → ∀ f : ℝ → ℝ,
      (∀ t ∈ Icc (1 / 2 : ℝ) 1, |f t| ≤ 1) → |band m f| ≤ 12 * Real.log n / n := by
  have hlim := h (fun _ => 1) continuousOn_const
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (9:ℝ) / 4 * 1 < 3 by norm_num)))
  refine ⟨k + 2, ?_⟩
  intro n m hm hmn hnm f hf
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnm' : (n : ℝ) ≤ 4 * m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) < m := by linarith
  have hband : (m : ℝ) * band m (fun _ => 1) ≤ 3 * Real.log m :=
    ((div_lt_iff₀ (Real.log_pos hm')).mp (hk m (by omega))).le
  apply (le_div_iff₀ hn').mpr
  calc
    _ ≤ |band m f| * (4 * m) := mul_le_mul_of_nonneg_left hnm' (abs_nonneg _)
    _ = 4 * (m * |band m f|) := by ring
    _ ≤ 4 * (m * band m (fun _ => 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_band_le_band_one m (hc m) hf) hm0.le) (by norm_num)
    _ ≤ 12 * Real.log n := by linarith [Real.log_le_log hm0 hmn']

theorem fold_bounds (h : Concentration) (hc : ∀ n, Continuous (slopeLength n)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ᶠ n : ℕ in atTop, |foldRemainder n| ≤ C * (1 / 4 : ℝ) ^ n) ∧
      (∀ᶠ n : ℕ in atTop, ∀ l < n, |foldTerm n l| ≤ C) ∧
      (∀ᶠ n : ℕ in atTop, ∀ l ≤ n / 2, |foldTerm n l| ≤ C * Real.log n / n) := by
  refine ⟨24, by norm_num, Eventually.of_forall remainder_bound, ?_, ?_⟩
  · apply Eventually.of_forall
    intro n l _
    unfold foldTerm
    exact (abs_add_le _ _).trans ((add_le_add (unit_band_bound _ (direct_bound l))
      (unit_band_bound _ (reflected_bound l))).trans (by norm_num))
  · obtain ⟨M, hM⟩ := eventual_band_estimate h hc
    filter_upwards [eventually_ge_atTop (4 * M + 8)] with n hn
    intro l hl
    have h₁ := hM n (n - l) (by omega) (by omega) (by omega) _ (direct_bound l)
    have h₂ := hM n (n - l - 1) (by omega) (by omega) (by omega) _ (reflected_bound l)
    unfold foldTerm
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by ring_nf; exact le_rfl))

end Favard
