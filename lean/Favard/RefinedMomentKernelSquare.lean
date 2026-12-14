import Favard.RefinedMomentKernelFourier

/-! The linear spectral square bound for the actual smoothed projected law. -/
noncomputable section
open MeasureTheory FourierTransform
open scoped BoundedContinuousFunction
namespace Favard

/-- Difference of the two adjacent dilates of a real Fourier multiplier. -/
def refinedKernelDifference (k : ℝ → ℝ) (b : ℕ) (ξ : ℝ) : ℝ :=
  k (ξ/(4:ℝ)^(b+1))-k (ξ/(4:ℝ)^b)

private theorem refinedKernel_scale_integrable {k : ℝ → ℝ} (hkI : Integrable k) (b : ℕ) :
    Integrable (fun ξ => k (ξ/(4:ℝ)^b)) := by
  simpa only [div_eq_inv_mul] using hkI.comp_mul_left' (inv_ne_zero (by positivity : (4:ℝ)^b ≠ 0))

private theorem refinedDiff_mul_integrable {k : ℝ → ℝ} (hkI : Integrable k) (b : ℕ) (t : ℝ) :
    Integrable (fun ξ => refinedDiffMultiplier t ξ * k (ξ/(4:ℝ)^b)) := by
  have h := refinedKernel_scale_integrable hkI b
  exact h.norm.mono' ((refinedDiffMultiplier_continuous t).measurable.aemeasurable.mul h.aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [norm_mul,Real.norm_of_nonneg (refinedDiffMultiplier_nonneg t ξ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (refinedDiffMultiplier_le_one t ξ))

theorem refinedSmoothProfile_zero_spectrum (ψ : ℝ →ᵇ ℝ) {k : ℝ → ℝ} (hk : Measurable k)
    (hkI : Integrable k) (hInv : ∀ x, (ψ x : ℂ) = 𝓕⁻ (fun ξ => (k ξ : ℂ)) x) (b : ℕ) (t : ℝ) :
    refinedSmoothProfile ψ b t 0 = ∫ ξ, refinedDiffMultiplier t ξ * k (ξ/(4:ℝ)^b) := by
  apply Complex.ofReal_injective
  have h := refinedSmoothProfile_inverse ψ (Complex.continuous_ofReal.measurable.comp hk)
    (Complex.ofRealLI.toContinuousLinearMap.integrable_comp hkI) hInv b t 0
  simp only [mul_zero,refinedKernelPhase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul] at h
  have he : (↑(∫ ξ, refinedDiffMultiplier t ξ * k (ξ/(4:ℝ)^b)) : ℂ) =
      ∫ ξ, (refinedDiffMultiplier t ξ : ℂ)*(k (ξ/(4:ℝ)^b) : ℂ) := by
    simpa only [Function.comp_apply,Complex.ofRealLI_apply,Complex.ofReal_mul] using
      (Complex.ofRealLI.integral_comp_comm (fun ξ => refinedDiffMultiplier t ξ * k (ξ/(4:ℝ)^b))).symm
  exact h.trans he.symm

/-- The nonnegative adjacent multiplier turns the linear zero-state identity
into the spatial Fourier square estimate used in (4). -/
theorem refinedSmoothProfile_spectral_square_le (ψ : ℝ →ᵇ ℝ) {k : ℝ → ℝ}
    (hk : Measurable k) (hkI : Integrable k)
    (hInv : ∀ x, (ψ x : ℂ) = 𝓕⁻ (fun ξ => (k ξ : ℂ)) x)
    {M : ℝ} (hM : 0 ≤ M) (hk₀ : ∀ ξ, 0 ≤ k ξ) (hkM : ∀ ξ, k ξ ≤ M)
    (hkMono : ∀ {x y}, |x| ≤ |y| → k y ≤ k x) (b : ℕ) (t : ℝ) :
    (∫ ξ, refinedDiffMultiplier t ξ * (refinedKernelDifference k b ξ)^2) ≤
       M*(refinedSmoothProfile ψ (b+1) t 0-refinedSmoothProfile ψ b t 0) := by
  have hΔ₀ (ξ : ℝ) : 0 ≤ refinedKernelDifference k b ξ := by
    unfold refinedKernelDifference
    apply sub_nonneg.mpr (hkMono ?_)
    rw [abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^(b+1)),
      abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^b)]
    exact div_le_div_of_nonneg_left (abs_nonneg ξ) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hΔM (ξ : ℝ) : refinedKernelDifference k b ξ ≤ M := by
    exact (sub_le_self _ (hk₀ _)).trans (hkM _)
  have hI : Integrable (fun ξ => refinedDiffMultiplier t ξ * refinedKernelDifference k b ξ) := by
    apply ((refinedDiff_mul_integrable hkI (b+1) t).sub (refinedDiff_mul_integrable hkI b t)).congr
    exact Filter.Eventually.of_forall fun ξ => by
      change refinedDiffMultiplier t ξ * k (ξ/(4:ℝ)^(b+1)) -
        refinedDiffMultiplier t ξ * k (ξ/(4:ℝ)^b) = _
      simp only [refinedKernelDifference,mul_sub]
  have he : (∫ ξ, refinedDiffMultiplier t ξ * refinedKernelDifference k b ξ) =
      refinedSmoothProfile ψ (b+1) t 0-refinedSmoothProfile ψ b t 0 := by
    simp only [refinedKernelDifference,mul_sub]
    rw [integral_sub (refinedDiff_mul_integrable hkI (b+1) t) (refinedDiff_mul_integrable hkI b t),
      ← refinedSmoothProfile_zero_spectrum ψ hk hkI hInv, ← refinedSmoothProfile_zero_spectrum ψ hk hkI hInv]
  rw [← he,← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
    mul_nonneg (refinedDiffMultiplier_nonneg t ξ) (sq_nonneg _)) (hI.const_mul _) ?_
  exact Filter.Eventually.of_forall fun ξ => by
    change refinedDiffMultiplier t ξ * (refinedKernelDifference k b ξ)^2 ≤
      M*(refinedDiffMultiplier t ξ*refinedKernelDifference k b ξ)
    rw [pow_two,← mul_assoc,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hΔM ξ) (mul_nonneg (refinedDiffMultiplier_nonneg t ξ) (hΔ₀ ξ))

/-- Application to the actual zero-state increment, with a quantitative spatial tail. -/
theorem refinedSmoothProfile_spectral_square_tail (ψ : ℝ →ᵇ ℝ) {k : ℝ → ℝ}
    (hk : Measurable k) (hkI : Integrable k)
    (hInv : ∀ x, (ψ x : ℂ) = 𝓕⁻ (fun ξ => (k ξ : ℂ)) x)
    {M : ℝ} (hM : 0 ≤ M) (hk₀ : ∀ ξ, 0 ≤ k ξ) (hkM : ∀ ξ, k ξ ≤ M)
    (hkMono : ∀ {x y}, |x| ≤ |y| → k y ≤ k x)
    (b : ℕ) {t δ C m : ℝ}
    (ht : 0 ≤ t) (hδ : 0 < δ) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hψe : Function.Even (ψ : ℝ → ℝ)) (hψ : ∀ y, δ ≤ |y| → |ψ y| ≤ C*|y|^(-m))
    (h₁ : 1+δ ≤ normShift t) (h₂ : 1+δ ≤ 3-normShift t) :
    (∫ ξ, refinedDiffMultiplier t ξ * (refinedKernelDifference k b ξ)^2) ≤
      M*(2*refinedSmoothRate ψ b t+(5/2)*((4:ℝ)^b*(C*((4:ℝ)^b*δ)^(-m)))) := by
  apply (refinedSmoothProfile_spectral_square_le ψ hk hkI hInv hM hk₀ hkM hkMono b t).trans
  apply mul_le_mul_of_nonneg_left _ hM
  have h := refinedSmoothProfile_zero_increment ψ b ht hδ hC hm hψe hψ h₁ h₂
  linarith only [h,le_abs_self (refinedSmoothProfile ψ (b+1) t 0-refinedSmoothProfile ψ b t 0-2*refinedSmoothRate ψ b t)]

end Favard
