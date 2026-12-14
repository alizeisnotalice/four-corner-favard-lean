import Favard.RefinedMomentKernelChosen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Actual compact support and second-order low-frequency bounds for the multiplier. -/
noncomputable section
open MeasureTheory Set Complex FourierTransform SchwartzMap
open scoped SchwartzMap
namespace Favard

private theorem chosenProfile_fourier (x : ℝ) :
    𝓕 (fun y => (refinedChosenProfile y : ℂ)) x = (refinedChosenSpectrum x : ℂ) := by
  let ψ := refinedChosenProfile.postcompCLM Complex.ofRealCLM
  let k := refinedChosenSpectrum.postcompCLM Complex.ofRealCLM
  have he : ψ = 𝓕⁻ k := by
    ext ξ
    change (refinedChosenProfile ξ : ℂ) = _
    have hk := congr_fun (SchwartzMap.fourierInv_coe k) ξ
    rw [hk]
    exact refinedChosenProfile_inverse ξ
  calc
    _ = (𝓕 ψ) x := (congr_fun (SchwartzMap.fourier_coe ψ) x).symm
    _ = k x := by rw [he,fourier_fourierInv_eq]
    _ = _ := rfl

theorem refinedChosenSpectrum_cosine (ξ : ℝ) :
    refinedChosenSpectrum ξ = ∫ y, Real.cos (2*Real.pi*(y*ξ))*refinedChosenProfile y := by
  have h := chosenProfile_fourier ξ
  rw [refinedKernel_fourier_eq] at h
  let G := fun y => refinedKernelPhase (-(y*ξ))*(refinedChosenProfile y : ℂ)
  have hG₀ : Continuous G := (refinedKernelPhase_continuous.comp
      ((continuous_id.mul continuous_const).neg)).mul
    (Complex.continuous_ofReal.comp refinedChosenProfile.continuous)
  have hG : Integrable G := refinedChosenProfile.integrable.norm.mono' hG₀.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simp [G])
  have he : (∫ y, G y).re = refinedChosenSpectrum ξ := by
    change (∫ y, refinedKernelPhase (-(y*ξ))*(refinedChosenProfile y : ℂ)).re = _
    rw [h,Complex.ofReal_re]
  rw [← he]
  have hRe : (∫ y, G y).re = ∫ y, (G y).re := (Complex.reCLM.integral_comp_comm hG).symm
  rw [hRe]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    have hPhase (v : ℝ) : (refinedKernelPhase v).re = Real.cos (2*Real.pi*v) := by
      simp [refinedKernelPhase,Complex.exp_re]
    change (refinedKernelPhase (-(y*ξ))*(refinedChosenProfile y : ℂ)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hPhase,mul_neg,
      Real.cos_neg]

private theorem one_sub_cos_quadratic (v : ℝ) : 1-Real.cos v ≤ v^2/2 := by
  have h := pow_le_pow_left₀ (abs_nonneg (Real.sin (v/2))) (Real.abs_sin_le_abs (x := v/2)) 2
  rw [sq_abs,sq_abs] at h
  rw [show v=2*(v/2) by ring,Real.cos_two_mul_eq_one_sub]
  nlinarith only [h]

/-- The second spatial moment gives a direct quadratic Fourier modulus,
with no derivative approximation. -/
theorem refinedChosenSpectrum_quadratic (ξ : ℝ) :
    refinedChosenSpectrum 0-refinedChosenSpectrum ξ ≤
      (2*Real.pi^2*(∫ y, y^2*refinedChosenProfile y))*ξ^2 := by
  have hI : Integrable (fun y => Real.cos (2*Real.pi*(y*ξ))*refinedChosenProfile y) := by
    have hm : Continuous (fun y : ℝ => Real.cos (2*Real.pi*(y*ξ))*refinedChosenProfile y) :=
      (Real.continuous_cos.comp (by fun_prop)).mul refinedChosenProfile.continuous
    refine refinedChosenProfile.integrable.norm.mono' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun y => by
      change ‖Real.cos (2*Real.pi*(y*ξ))*refinedChosenProfile y‖ ≤ ‖refinedChosenProfile y‖
      rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hM : Integrable (fun y => y^2*refinedChosenProfile y) := by
    simpa only [Real.norm_eq_abs,sq_abs,abs_of_nonneg (refinedChosenProfile_nonneg _)] using
      refinedChosenProfile.integrable_pow_mul volume 2
  rw [refinedChosenSpectrum_cosine 0,refinedChosenSpectrum_cosine ξ]
  simp only [mul_zero,Real.cos_zero,one_mul]
  rw [← integral_sub refinedChosenProfile.integrable hI,
    show 2*Real.pi^2*(∫ y, y^2*refinedChosenProfile y)*ξ^2 =
      (2*Real.pi^2*ξ^2)*(∫ y, y^2*refinedChosenProfile y) by ring,← integral_const_mul]
  apply integral_mono_ae (refinedChosenProfile.integrable.sub hI) (hM.const_mul _)
  exact Filter.Eventually.of_forall fun y => by
    change refinedChosenProfile y-Real.cos (2*Real.pi*(y*ξ))*refinedChosenProfile y ≤ _
    rw [← one_sub_mul]
    have h := one_sub_cos_quadratic (2*Real.pi*(y*ξ))
    have he : (2*Real.pi*(y*ξ))^2/2 = 2*Real.pi^2*ξ^2*y^2 := by ring
    rw [he] at h
    exact (mul_le_mul_of_nonneg_right h (refinedChosenProfile_nonneg y)).trans_eq (by ring)

/-- All adjacent multiplier differences are nonnegative and have a quadratic
small-frequency upper bound at the actual smoothing scale. -/
theorem refinedChosenDifference_quadratic (b : ℕ) (ξ : ℝ) :
    0 ≤ refinedKernelDifference refinedChosenSpectrum b ξ ∧
    refinedKernelDifference refinedChosenSpectrum b ξ ≤
      (2*Real.pi^2*(∫ y, y^2*refinedChosenProfile y))*(ξ/(4:ℝ)^b)^2 := by
  unfold refinedKernelDifference
  constructor
  · apply sub_nonneg.mpr
    apply refinedChosenSpectrum_radial
    rw [abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^(b+1)),
      abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^b)]
    exact div_le_div_of_nonneg_left (abs_nonneg ξ) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · have h := refinedChosenSpectrum_radial (show |(0:ℝ)| ≤ |ξ/(4:ℝ)^(b+1)| by simp)
    exact (sub_le_sub_right h _).trans (refinedChosenSpectrum_quadratic _)

/-- The multiplier difference vanishes outside the frequency cutoff of the fine profile. -/
theorem refinedChosenDifference_off (b : ℕ) {ξ : ℝ} (hξ : (4:ℝ)^b/2 < |ξ|) :
    refinedKernelDifference refinedChosenSpectrum b ξ = 0 := by
  have h (j : ℕ) (hj : j ≤ b+1) : 1/8 < |ξ/(4:ℝ)^j| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)^j),lt_div_iff₀ (by positivity : 0 < (4:ℝ)^j)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj)
      (by norm_num : (0:ℝ) ≤ 1/8)
    rw [pow_succ,show (1/8:ℝ)*((4:ℝ)^b*4)=(4:ℝ)^b/2 by ring] at hh
    exact hh.trans_lt hξ
  unfold refinedKernelDifference
  rw [refinedChosenSpectrum_off (h (b+1) (le_refl _)),refinedChosenSpectrum_off (h b (by omega)),sub_zero]

end Favard
