import Favard.Energy

/-! The two middle pieces give the only non-null first-digit collision
in the slope band [1/2,1]. Reflection turns the correlation into a convolution. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard

theorem Z_reflect (n : ℕ) (t x : ℝ) : Z n t (1-x) = Z n t x := by
  induction n generalizing x with
  | zero =>
    have h : 1-x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [Z, Set.indicator, h]
  | succ n ih =>
    rw [Z_succ, Z_succ, show 4*(1-x) = 1-(4*x-3) by ring,
      show 1-(4*x-3)-normShift t = 1-(4*x-(3-normShift t)) by ring,
      show 1-(4*x-3)-(3-normShift t) = 1-(4*x-normShift t) by ring,
      show 1-(4*x-3)-3 = 1-4*x by ring, ih, ih, ih, ih]
    ring

theorem integrable_Z_mul_reflect (n : ℕ) (t a : ℝ) :
    Integrable (fun x => Z n t x * Z n t (a-x)) := by
  have h := integrable_Z n t
  exact h.mul_bdd (h.comp_sub_left a).aestronglyMeasurable (c := 4 ^ n)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Z_nonneg n t (a-x))]
      exact Z_le_pow n t (a-x))

private theorem sq_fourCopies_ae (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    ∀ᵐ x : ℝ, Z (n+1) t x ^ 2 = fourCopies t (fun y => Z n t y ^ 2) x +
      2 * (Z n t (4*x-(3-normShift t)) * Z n t (4*x-normShift t)) := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hleft (y : ℝ) (hy : y < 0) : Z n t y = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (Z_nonneg n t y)
    exact hy.not_ge (Z_pos_subset n ht h).1
  have hright (y : ℝ) (hy : 1 < y) : Z n t y = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (Z_nonneg n t y)
    exact hy.not_ge (Z_pos_subset n ht h).2
  filter_upwards [volume.ae_ne (1/4 : ℝ), volume.ae_ne (3/4 : ℝ)] with x hx hy
  rw [Z_succ, fourCopies]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [hleft (4*x-normShift t) (by linarith), hleft (4*x-(3-normShift t)) (by linarith),
      hleft (4*x-3) (by linarith)]
    ring
  rw [hright (4*x) (by linarith)]
  rcases lt_or_gt_of_ne hy with h' | h'
  · rw [hleft (4*x-3) (by linarith)]
    ring
  · rw [hright (4*x-normShift t) (by linarith), hright (4*x-(3-normShift t)) (by linarith)]
    ring

theorem energy_succ (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energy (n+1) t = energy n t + (1/2) * ∫ x : ℝ,
      Z n t x * Z n t (4*((t-1/2)/(1+t))-x) := by
  let a := 4*((t-1/2)/(1+t))
  let b := 3 - normShift t
  let f := fun x => Z n t x * Z n t (a-x)
  have hf : Integrable f := integrable_Z_mul_reflect n t a
  have hg : Integrable (fun x => f (4*x-b)) := (hf.comp_sub_right b).comp_mul_left' (by norm_num)
  have h₀ : 0 < 1+t := by linarith
  have hshift : a = 2 * normShift t - 2 := by
    unfold a normShift
    field_simp
    ring
  have he : ∀ᵐ x : ℝ, Z (n+1) t x ^ 2 = fourCopies t (fun y => Z n t y ^ 2) x +
      2 * f (4*x-b) := by
    filter_upwards [sq_fourCopies_ae n hl hu] with x hx
    unfold f b
    rw [hx, show a - (4*x - (3 - normShift t)) = 1-(4*x-normShift t) by linarith, Z_reflect]
  have hI : (∫ x : ℝ, f (4*x-b)) = (4 : ℝ)⁻¹ * ∫ x, f x := by
    rw [Measure.integral_comp_mul_left (fun y => f (y-b)) 4, integral_sub_right_eq_self]
    norm_num
  change (∫ x : ℝ, Z (n+1) t x ^ 2) = (∫ x, Z n t x ^ 2) + (1/2) * ∫ x, f x
  rw [integral_congr_ae he, integral_add (integrable_fourCopies (integrable_Z_sq n t) t)
    (hg.const_mul 2), integral_fourCopies (integrable_Z_sq n t), integral_const_mul, hI]
  ring

theorem energyIncrement_eq_convolution (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energyIncrement n t = (1/4) * ∫ x : ℝ, Z n t x * Z n t (4*((t-1/2)/(1+t))-x) := by
  rw [energyIncrement, energy_succ n hl hu]
  ring

theorem energyIncrement_zero {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energyIncrement 0 t = (t-1/2)/(1+t) := by
  let a := 4*((t-1/2)/(1+t))
  have hp : 0 < 1+t := by linarith
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (div_nonneg (by linarith) hp.le)
  have hb : a ≤ 1 := by
    unfold a
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  have he : (fun x => Z 0 t x * Z 0 t (a-x)) = (Icc 0 a).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases h : x ∈ Icc 0 a
    · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.trans hb⟩
      have hy : a-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Z,h,hx,hy]
    · rw [Set.indicator_of_notMem h]
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · have hy : a-x ∉ Icc (0 : ℝ) 1 := fun hy => h ⟨hx.1, by linarith [hy.1]⟩
        simp [Z,hy]
      · simp [Z,hx]
  rw [energyIncrement_eq_convolution 0 hl hu]
  change (1/4 : ℝ) * (∫ x, Z 0 t x * Z 0 t (a-x)) = _
  rw [he, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, sub_zero,
    max_eq_left ha, smul_eq_mul]
  unfold a
  ring

end Favard
