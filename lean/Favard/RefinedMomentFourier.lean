import Favard.RefinedMomentTests

/-! Exact digit cancellation and Fourier interpolation in the smoothed increment estimate. -/
noncomputable section
open MeasureTheory
namespace Favard

/-- The central digit cancels at zero. Reflection combines the two opposite pairs. -/
theorem refined_transfer_zero (u : ℝ) {f : ℝ → ℝ} (he : Function.Even f) :
    (1/4:ℝ)*transfer u f 0-f 0 =
      (1/2:ℝ)*f (3-2*u) + f u + f (3-u) + (1/2:ℝ)*f 3 := by
  have h : u-(3-u)=-(3-2*u) := by ring
  have h' : 3-u-u=3-2*u := by ring
  rw [transfer_eq_nine]
  simp only [mul_zero, zero_add, zero_sub, h, h', he u, he (3-u), he 3, he (3-2*u)]
  ring

/-- For a real even profile, a common tail bound beyond the three nearby digits
gives the precise error permitted in the linear Fourier estimate. -/
theorem refined_transfer_zero_tail {u E : ℝ} {f : ℝ → ℝ}
    (he : Function.Even f) (hu : |f u| ≤ E) (hv : |f (3-u)| ≤ E) (h₃ : |f 3| ≤ E) :
    |(1/4:ℝ)*transfer u f 0-f 0-(1/2:ℝ)*f (3-2*u)| ≤ (5/2)*E := by
  rw [refined_transfer_zero u he]
  rw [show (1/2:ℝ)*f (3-2*u)+f u+f (3-u)+(1/2:ℝ)*f 3-(1/2:ℝ)*f (3-2*u) =
    (f u+f (3-u))+(1/2:ℝ)*f 3 by ring]
  calc
    _ ≤ |f u+f (3-u)| + |(1/2:ℝ)*f 3| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [abs_add_le (f u) (f (3-u))]

/-- The Hölder step between the linear and (5/2)-power spectral integrals.
The nonnegative multiplier weight occurs to power one in every integral. -/
theorem refined_fourier_interpolation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a v : α → ℝ} (ha : ∀ x, 0 ≤ a x) (hv : ∀ x, 0 ≤ v x)
    (h₁ : Integrable (fun x => a x*v x) μ)
    (h₂ : Integrable (fun x => a x^(5/2:ℝ)*v x) μ) :
    (∫ x, a x^2*v x ∂μ) ≤
      (∫ x, a x*v x ∂μ)^(1/3:ℝ)*(∫ x, a x^(5/2:ℝ)*v x ∂μ)^(2/3:ℝ) := by
  let f := fun x => (a x*v x)^(1/3:ℝ)
  let g := fun x => (a x^(5/2:ℝ)*v x)^(2/3:ℝ)
  have hf₀ (x) : 0 ≤ f x := Real.rpow_nonneg (mul_nonneg (ha x) (hv x)) _
  have hg₀ (x) : 0 ≤ g x := Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (ha x) _) (hv x)) _
  have hf₁ (x) : f x^(3:ℝ) = a x*v x := by
    dsimp [f]
    rw [← Real.rpow_mul (mul_nonneg (ha x) (hv x))]
    norm_num
  have hg₁ (x) : g x^(3/2:ℝ) = a x^(5/2:ℝ)*v x := by
    dsimp [g]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (ha x) _) (hv x))]
    norm_num
  have hf : MemLp f (ENNReal.ofReal 3) μ := by
    apply (integrable_norm_rpow_iff (p := ENNReal.ofReal 3) _ (by simp) (by simp)).mp
    · simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3), Real.norm_of_nonneg (hf₀ _),hf₁] using h₁
    · exact ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).measurable.comp_aemeasurable h₁.aemeasurable).aestronglyMeasurable
  have hg : MemLp g (ENNReal.ofReal (3/2)) μ := by
    apply (integrable_norm_rpow_iff (p := ENNReal.ofReal (3/2)) _ (by norm_num) (by simp)).mp
    · simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/2), Real.norm_of_nonneg (hg₀ _),hg₁] using h₂
    · exact ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/3)).measurable.comp_aemeasurable h₂.aemeasurable).aestronglyMeasurable
  have hprod (x) : f x*g x = a x^2*v x := by
    dsimp [f,g]
    rw [Real.mul_rpow (ha x) (hv x), Real.mul_rpow (Real.rpow_nonneg (ha x) _) (hv x),
      ← Real.rpow_mul (ha x), mul_mul_mul_comm, ← Real.rpow_add' (ha x) (by norm_num),
      ← Real.rpow_add' (hv x) (by norm_num)]
    norm_num [Real.rpow_ofNat]
  have hpair : Real.HolderConjugate 3 (3/2) := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpair (Filter.Eventually.of_forall hf₀)
    (Filter.Eventually.of_forall hg₀) hf hg
  simpa only [hprod,hf₁,hg₁,show (1:ℝ)/(3/2) = 2/3 by norm_num] using h

end Favard
