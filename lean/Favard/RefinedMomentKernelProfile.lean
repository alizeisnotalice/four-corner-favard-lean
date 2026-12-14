import Favard.RefinedMomentKernelCutoff
import Favard.RefinedMomentKernelConvolution
import Favard.RefinedMomentKernelSquare

/-! A concrete nonnegative smoothing profile and a monotone compact spectrum. -/
noncomputable section
open MeasureTheory Set FourierTransform SchwartzMap
open scoped BoundedContinuousFunction ComplexConjugate SchwartzMap ContDiff
namespace Favard

private def smallCutoff (x : ℝ) : ℝ := refinedCutoffProfile 1 (32*x)

private theorem smallCutoff_nonneg (x : ℝ) : 0 ≤ smallCutoff x :=
  Real.smoothTransition.nonneg _

private theorem smallCutoff_plateau {x : ℝ} (hx : |x| ≤ 1/32) :
    smallCutoff x = 1 := by
  apply refinedCutoffProfile_plateau (by norm_num : (0:ℝ) ≤ 1)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith

private theorem smallCutoff_off {x : ℝ} (hx : 1/16 ≤ |x|) : smallCutoff x = 0 := by
  apply refinedCutoffProfile_off (by norm_num : (0:ℝ) ≤ 1)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith

private theorem smallCutoff_even : Function.Even smallCutoff := by
  intro x
  unfold smallCutoff
  rw [mul_neg,refinedCutoffProfile_even 1]

private theorem smallCutoff_radial {x y : ℝ} (hxy : |x| ≤ |y|) :
    smallCutoff y ≤ smallCutoff x := by
  unfold smallCutoff refinedCutoffProfile
  apply Real.smoothTransition.monotone
  apply div_le_div_of_nonneg_right _ (by norm_num)
  nlinarith only [sq_le_sq.mpr hxy]

private def smallSchwartz : 𝓢(ℝ, ℝ) := by
  apply HasCompactSupport.toSchwartzMap (f := smallCutoff)
  · apply HasCompactSupport.intro (isCompact_Icc (a := -(1/16:ℝ)) (b := 1/16))
    intro x hx
    exact smallCutoff_off (le_of_not_ge fun h => hx (abs_le.mp h))
  · unfold smallCutoff refinedCutoffProfile
    exact Real.smoothTransition.contDiff.comp (by fun_prop)

private def smallComplex : 𝓢(ℝ, ℂ) :=
  smallSchwartz.postcompCLM Complex.ofRealCLM

private def profileComplex : 𝓢(ℝ, ℂ) := 𝓕⁻ smallComplex

private def profileRoot : 𝓢(ℝ, ℝ) :=
  profileComplex.postcompCLM Complex.reCLM

private def smallConvolution : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) smallComplex smallComplex

/-- Real Schwartz spectrum of the smoothing profile. -/
def refinedChosenSpectrum : 𝓢(ℝ, ℝ) :=
  smallConvolution.postcompCLM Complex.reCLM

/-- Nonnegative real Schwartz smoothing profile with compact Fourier support. -/
def refinedChosenProfile : 𝓢(ℝ, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) profileRoot profileRoot

private theorem smallConvolution_real (x : ℝ) :
    smallConvolution x = (refinedRealSelfConvolution smallCutoff x : ℂ) := by
  rw [smallConvolution,SchwartzMap.convolution_apply,MeasureTheory.convolution_def]
  change (∫ v, (smallCutoff v : ℂ)*(smallCutoff (x-v) : ℂ)) = _
  simpa only [Function.comp_apply,Complex.ofRealLI_apply,Complex.ofReal_mul,refinedRealSelfConvolution] using
    (Complex.ofRealLI.integral_comp_comm (μ := volume) (fun v => smallCutoff v*smallCutoff (x-v)))

theorem refinedChosenSpectrum_eq_conv (x : ℝ) :
    refinedChosenSpectrum x = refinedRealSelfConvolution smallCutoff x := by
  rw [refinedChosenSpectrum,postcompCLM_apply,smallConvolution_real]
  simp

theorem refinedChosenSpectrum_nonneg (x : ℝ) : 0 ≤ refinedChosenSpectrum x := by
  rw [refinedChosenSpectrum_eq_conv]
  exact refinedRealSelfConvolution_nonneg smallCutoff_nonneg x

theorem refinedChosenSpectrum_off {x : ℝ} (hx : 1/8 < |x|) :
    refinedChosenSpectrum x = 0 := by
  rw [refinedChosenSpectrum_eq_conv,refinedRealSelfConvolution]
  apply MeasureTheory.integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall fun v => by
    change smallCutoff v*smallCutoff (x-v)=0
    by_cases hv : 1/16 ≤ |v|
    · rw [smallCutoff_off hv,zero_mul]
    · have hh : |x| ≤ |x-v|+|v| := by simpa using abs_add_le (x-v) v
      rw [smallCutoff_off (x := x-v) (by linarith [lt_of_not_ge hv]),mul_zero]

theorem refinedChosenSpectrum_even : Function.Even refinedChosenSpectrum := by
  intro x
  rw [refinedChosenSpectrum_eq_conv,refinedChosenSpectrum_eq_conv]
  exact refinedRealSelfConvolution_even smallCutoff_even x

theorem refinedChosenSpectrum_radial {x y : ℝ} (hxy : |x| ≤ |y|) :
    refinedChosenSpectrum y ≤ refinedChosenSpectrum x := by
  have he (v : ℝ) : refinedChosenSpectrum |v| = refinedChosenSpectrum v := by
    cases le_total 0 v with
    | inl h => rw [abs_of_nonneg h]
    | inr h => rw [abs_of_nonpos h,refinedChosenSpectrum_even]
  rw [← he y,← he x,refinedChosenSpectrum_eq_conv,refinedChosenSpectrum_eq_conv]
  exact refinedRealSelfConvolution_mono smallSchwartz.toBoundedContinuousFunction smallSchwartz.integrable
    smallCutoff_radial (abs_nonneg x) hxy

private theorem refinedInvSchwartz_atNeg (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕⁻ f) x = (𝓕 f) (-x) := by
  exact (congr_fun (SchwartzMap.fourierInv_coe f) x).trans
    ((Real.fourierInv_eq_fourier_neg (f : ℝ → ℂ) x).trans
      ((congr_fun (SchwartzMap.fourier_coe f) (-x)).symm))

private theorem profileComplex_real (x : ℝ) :
    (profileRoot x : ℂ) = profileComplex x := by
  have hw : profileComplex x = 𝓕⁻ (fun y => (smallCutoff y : ℂ)) x :=
    congr_fun (SchwartzMap.fourierInv_coe smallComplex) x
  rw [profileRoot,postcompCLM_apply,hw]
  exact refinedKernel_fourierInv_real smallCutoff_even x

theorem refinedChosenProfile_inverse (x : ℝ) :
    (refinedChosenProfile x : ℂ) = 𝓕⁻ (fun ξ => (refinedChosenSpectrum ξ : ℂ)) x := by
  have hk : (fun ξ => (refinedChosenSpectrum ξ : ℂ)) = (smallConvolution : ℝ → ℂ) := by
    funext ξ
    rw [refinedChosenSpectrum_eq_conv,smallConvolution_real]
  rw [hk,← SchwartzMap.fourierInv_coe,refinedInvSchwartz_atNeg,
    smallConvolution,fourier_convolution,pairing_apply_apply,ContinuousLinearMap.mul_apply']
  rw [refinedChosenProfile,pairing_apply_apply,ContinuousLinearMap.mul_apply',Complex.ofReal_mul,
    profileComplex_real]
  simp only [profileComplex,refinedInvSchwartz_atNeg]

theorem refinedChosenProfile_nonneg (x : ℝ) : 0 ≤ refinedChosenProfile x := by
  rw [refinedChosenProfile,pairing_apply_apply,ContinuousLinearMap.mul_apply',← pow_two]
  exact sq_nonneg _

theorem refinedChosenProfile_even : Function.Even refinedChosenProfile := by
  intro x
  apply Complex.ofReal_injective
  rw [refinedChosenProfile_inverse,refinedChosenProfile_inverse,
    refinedKernel_fourierInv_eq,refinedKernel_fourierInv_eq]
  let F := fun ξ : ℝ => refinedKernelPhase (ξ*x)*(refinedChosenSpectrum ξ : ℂ)
  have h (ξ : ℝ) : refinedKernelPhase (ξ*(-x))*(refinedChosenSpectrum ξ : ℂ) = F (-ξ) := by
    dsimp [F]
    rw [refinedChosenSpectrum_even,neg_mul,mul_neg]
  simp_rw [h]
  have he := Measure.integral_comp_mul_left F (-1)
  simpa only [neg_one_mul,inv_neg,inv_one,abs_neg,abs_one,one_smul] using he

private theorem smallCutoff_mass : (1/16:ℝ) ≤ ∫ ξ, smallCutoff ξ := by
  let I := Icc (-(1/32:ℝ)) (1/32)
  have hI : Integrable (I.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hB : Integrable smallCutoff := smallSchwartz.integrable
  have h := integral_mono hI hB (fun ξ => by
    by_cases hξ : ξ ∈ I
    · rw [Set.indicator_of_mem hξ,smallCutoff_plateau (abs_le.mpr hξ)]
    · rw [Set.indicator_of_notMem hξ]
      exact smallCutoff_nonneg ξ)
  rw [integral_indicator_const (1:ℝ) measurableSet_Icc,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul,mul_one] at h
  exact (by norm_num : (1/16:ℝ) ≤ 1/32-(-(1/32:ℝ))).trans h

private theorem smallPhase_cos_le {x ξ : ℝ} (hx : |x| ≤ 2) (hξ : |ξ| ≤ 1/16) :
    (1/2:ℝ) ≤ Real.cos (2*Real.pi*(ξ*x)) := by
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  have h : |2*Real.pi*(ξ*x)| ≤ Real.pi/3 := by
    rw [abs_mul,abs_mul ξ x,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hξ hx (abs_nonneg _) (by norm_num)) (by positivity)).trans
      (by linarith only [Real.pi_pos])
  have he := Real.antitoneOn_cos (show |2*Real.pi*(ξ*x)| ∈ Icc (0:ℝ) Real.pi from
      ⟨abs_nonneg _, h.trans (by linarith)⟩)
    (show Real.pi/3 ∈ Icc (0:ℝ) Real.pi from ⟨by positivity, by linarith⟩) h
  rwa [Real.cos_pi_div_three,Real.cos_abs] at he

private theorem profileRoot_lower {x : ℝ} (hx : |x| ≤ 2) : (1/32:ℝ) ≤ profileRoot x := by
  let F := fun ξ => refinedKernelPhase (ξ*x)*(smallCutoff ξ : ℂ)
  have hF : Integrable F := by
    have hI : Integrable smallCutoff := smallSchwartz.integrable
    have hM : Measurable F := (refinedKernelPhase_continuous.measurable.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.measurable.comp (smallSchwartz.continuous.measurable))
    apply hI.norm.mono' hM.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ξ => by simp [F]
  have he : profileRoot x = ∫ ξ, (F ξ).re := by
    have hFourier : profileComplex x = 𝓕⁻ (fun y => (smallCutoff y : ℂ)) x :=
      congr_fun (SchwartzMap.fourierInv_coe smallComplex) x
    rw [profileRoot,postcompCLM_apply,hFourier,refinedKernel_fourierInv_eq]
    exact (integral_re hF).symm
  have hRe : Integrable (fun ξ => (F ξ).re) := Complex.reCLM.integrable_comp hF
  have hI : Integrable (fun ξ => (1/2:ℝ)*smallCutoff ξ) := smallSchwartz.integrable.const_mul _
  have h := integral_mono hI hRe (fun ξ => by
    change (1/2:ℝ)*smallCutoff ξ ≤ (refinedKernelPhase (ξ*x)*(smallCutoff ξ : ℂ)).re
    by_cases hξ : |ξ| ≤ 1/16
    · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      have hePhase : (refinedKernelPhase (ξ*x)).re=Real.cos (2*Real.pi*(ξ*x)) := by
        simp [refinedKernelPhase,Complex.exp_re]
      rw [hePhase]
      exact mul_le_mul_of_nonneg_right (smallPhase_cos_le hx hξ) (smallCutoff_nonneg ξ)
    · rw [smallCutoff_off (le_of_lt (lt_of_not_ge hξ))]
      simp)
  rw [integral_const_mul,← he] at h
  linarith only [h,smallCutoff_mass]

theorem refinedChosenProfile_lower {x : ℝ} (hx : |x| ≤ 2) :
    (1/1024:ℝ) ≤ refinedChosenProfile x := by
  rw [refinedChosenProfile,pairing_apply_apply,ContinuousLinearMap.mul_apply',← pow_two]
  calc
    _ = (1/32:ℝ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32) (profileRoot_lower hx) 2

theorem refinedChosenProfile_tail (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |refinedChosenProfile x| ≤ SchwartzMap.seminorm ℝ m 0 refinedChosenProfile/|x|^m := by
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hx) _)).mpr
  simpa only [Real.norm_eq_abs,mul_comm] using
    SchwartzMap.norm_pow_mul_le_seminorm ℝ refinedChosenProfile m x

end Favard
