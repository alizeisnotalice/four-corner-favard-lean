import Favard.Transfer
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Fourier transform of the unit triangle and its normalized dilates. -/

noncomputable section
open MeasureTheory Set
open scoped Convolution FourierTransform
namespace Favard

private def centeredBox : ℝ → ℂ := (Icc (-1/2 : ℝ) (1/2)).indicator (fun _ => 1)

private theorem integrable_centeredBox : Integrable centeredBox := by
  unfold centeredBox
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const measure_Icc_lt_top.ne

private theorem box_convolution :
    centeredBox ⋆[ContinuousLinearMap.mul ℂ ℂ] centeredBox = fun x => (tent x : ℂ) := by
  funext x
  have hmul : (fun y => centeredBox y * centeredBox (x-y)) =
      (Icc (max (-1/2) (x-1/2)) (min (1/2) (x+1/2))).indicator (fun _ => (1 : ℂ)) := by
    funext y
    have hy : y ∈ Icc (max (-1/2) (x-1/2)) (min (1/2) (x+1/2)) ↔
        y ∈ Icc (-1/2 : ℝ) (1/2) ∧ x-y ∈ Icc (-1/2 : ℝ) (1/2) := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;> linarith
    simp only [centeredBox, Set.indicator, hy, ite_and, ite_mul, one_mul, zero_mul]
  change (∫ y, centeredBox y * centeredBox (x-y)) = (tent x : ℂ)
  rw [hmul, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    Complex.real_smul, mul_one]
  congr 1
  rcases le_total 0 x with h | h
  · rw [tent, abs_of_nonneg h, max_eq_right (show (-1/2 : ℝ) ≤ x-1/2 by linarith),
      min_eq_left (show (1/2 : ℝ) ≤ x+1/2 by linarith)]
    congr 1
    ring
  · rw [tent, abs_of_nonpos h, max_eq_left (show x-1/2 ≤ (-1/2 : ℝ) by linarith),
      min_eq_right (show x+1/2 ≤ (1/2 : ℝ) by linarith)]
    congr 1
    ring

private theorem fourier_centeredBox (s : ℝ) : 𝓕 centeredBox s = (Real.sinc (Real.pi*s) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * s) * Complex.I) • centeredBox x) =
      (Icc (-1/2 : ℝ) (1/2)).indicator
        (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * s) * Complex.I)) := by
    funext x
    by_cases hx : x ∈ Icc (-1/2 : ℝ) (1/2) <;> simp [centeredBox, Set.indicator, smul_eq_mul]
  rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)]
  by_cases hs : s = 0
  · norm_num [hs, intervalIntegral.integral_const]
  let c : ℝ := -2 * Real.pi * s
  have hc : c ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hs
  have hc' : c/2 = -(Real.pi*s) := by unfold c; ring
  simp only [show ∀ x : ℝ, -2 * Real.pi * x * s = c*x from fun x => by unfold c; ring]
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => Complex.exp (t * Complex.I)) hc,
    show c * (-1/2) = -(c/2) by ring, show c * (1/2) = c/2 by ring, integral_exp_mul_I_eq_sinc,
    Complex.real_smul]
  have hreal : c⁻¹ * (2 * (c/2) * Real.sinc (c/2)) = Real.sinc (Real.pi*s) := by
    have hunit : c⁻¹ * (2 * (c/2)) = 1 := by field_simp
    rw [← mul_assoc, hunit, one_mul, hc', Real.sinc_neg]
  exact_mod_cast hreal

/-- The Fourier transform of the unit tent for the phase `exp(-2π i s x)`. -/
theorem fourier_tent (s : ℝ) :
    𝓕 (fun x => (tent x : ℂ)) s = (Real.sinc (Real.pi*s) : ℂ)^2 := by
  rw [← box_convolution, Real.fourier_mul_convolution_eq integrable_centeredBox integrable_centeredBox,
    fourier_centeredBox, pow_two]

/-- The unit tent identity in explicit integral form. -/
theorem integral_tent_mul_exp (s : ℝ) :
    (∫ x : ℝ, (tent x : ℂ) * Complex.exp (↑(-2 * Real.pi * s * x) * Complex.I)) =
      (Real.sinc (Real.pi*s) : ℂ)^2 := by
  rw [← fourier_tent s, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, mul_comm (tent _ : ℂ),
    show ∀ x : ℝ, -2 * Real.pi * s * x = -2 * Real.pi * x * s from fun x => by ring]

/-- A rescaled tent with unit integral when the scale `T` is positive. -/
def scaledTent (T x : ℝ) : ℝ := T * tent (T*x)

/-- The Fourier transform of the normalized dilation. -/
theorem fourier_scaledTent {T : ℝ} (hT : 0 < T) (s : ℝ) :
    𝓕 (fun x => (scaledTent T x : ℂ)) s = (Real.sinc (Real.pi*(s/T)) : ℂ)^2 := by
  rw [← fourier_tent (s/T), Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let F (x : ℝ) := Complex.exp (↑(-2 * Real.pi * x * (s/T)) * Complex.I) * (tent x : ℂ)
  have he : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * s) * Complex.I) • (scaledTent T x : ℂ)) =
      fun x => (T : ℂ) * F (T*x) := by
    funext x
    have hp : -2 * Real.pi * (T*x) * (s/T) = -2 * Real.pi * x * s := by field_simp
    dsimp only [F]
    rw [hp]
    simp only [smul_eq_mul, scaledTent, Complex.ofReal_mul]
    ring
  rw [he, integral_const_mul, Measure.integral_comp_mul_left F T,
    abs_of_pos (inv_pos.mpr hT), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hT.ne', Complex.ofReal_one, one_mul]
  rfl

private theorem sinc_abs_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div, ← one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)

/-- The Fourier transform is bounded by one at every frequency. -/
theorem norm_fourier_scaledTent_le_one {T : ℝ} (hT : 0 < T) (s : ℝ) :
    ‖𝓕 (fun x => (scaledTent T x : ℂ)) s‖ ≤ 1 := by
  rw [fourier_scaledTent hT, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← one_pow 2]
  exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) _

/-- The quadratic high-frequency decay of the triangular kernel. -/
theorem norm_fourier_scaledTent_le {T s : ℝ} (hT : 0 < T) (hs : s ≠ 0) :
    ‖𝓕 (fun x => (scaledTent T x : ℂ)) s‖ ≤ min 1 ((T/(Real.pi*|s|))^2) := by
  refine le_min (norm_fourier_scaledTent_le_one hT s) ?_
  rw [fourier_scaledTent hT, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h := sinc_abs_le_inv_abs (mul_ne_zero Real.pi_ne_zero (div_ne_zero hs hT.ne'))
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hT, ← mul_div_assoc Real.pi |s| T, inv_div] at h
  exact pow_le_pow_left₀ (abs_nonneg _) h _

private theorem abs_one_sub_sinc_sq_le (x : ℝ) : |1 - (Real.sinc x)^2| ≤ x^2 := by
  have hu := Real.sinc_le_one x
  have hl := Real.neg_one_le_sinc x
  have hsq : (Real.sinc x)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 1 + Real.sinc x)]
  rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
  by_cases hx : |x| < Real.pi/2
  · linarith only [Real.cos_le_sinc hx, Real.one_sub_sq_div_two_le_cos (x := x),
      show 0 ≤ (Real.sinc x)^2 - 2*Real.sinc x + 1 by nlinarith [sq_nonneg (1 - Real.sinc x)]]
  · have habs : 1 ≤ |x| := by linarith [le_of_not_gt hx, Real.two_le_pi]
    have hs : 1 ≤ x^2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) habs 2
      simpa only [one_pow, sq_abs] using hh
    linarith only [hs, sq_nonneg (Real.sinc x)]

/-- A quadratic bound for the error at low frequency, valid on the whole real line. -/
theorem norm_one_sub_fourier_scaledTent_le {T : ℝ} (hT : 0 < T) (s : ℝ) :
    ‖1 - 𝓕 (fun x => (scaledTent T x : ℂ)) s‖ ≤ Real.pi^2 * (s/T)^2 := by
  rw [fourier_scaledTent hT, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
  exact abs_one_sub_sinc_sq_le _

end Favard
