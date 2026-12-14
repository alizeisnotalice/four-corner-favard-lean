import Favard.RefinedMomentKernelFourier
import Mathlib.Analysis.Fourier.Convolution

/-! Radial monotonicity of the convolution of a real nonincreasing profile. -/
noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction
namespace Favard

/-- Real self-convolution of a bounded integrable kernel. -/
def refinedRealSelfConvolution (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ v, f v * f (x-v)

private theorem refined_real_reflect (f : ℝ → ℝ) (z : ℝ) :
    (∫ w, f (z-w)) = ∫ w, f w := by
  calc
    _ = ∫ w, (fun u => f (z+u)) ((-1:ℝ)*w) := by simp [sub_eq_add_neg]
    _ = ∫ w, f (z+w) := by rw [Measure.integral_comp_mul_left (fun u => f (z+u)) (-1)]; norm_num
    _ = _ := integral_add_left_eq_self f z

private theorem refined_real_reflect_integrable {f : ℝ → ℝ} (hf : Integrable f) (z : ℝ) :
    Integrable (fun v => f (z-v)) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (hf.comp_add_left z).comp_mul_left' (R := -1) (by norm_num)

private theorem refined_self_convolution_integrable (f : ℝ →ᵇ ℝ) (hf : Integrable (f : ℝ → ℝ))
    (z : ℝ) : Integrable (fun w => f w*f (z-w)) :=
  hf.mul_bdd ((f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (c := ‖f‖) (Filter.Eventually.of_forall (fun w => f.norm_coe_le_norm (z-w)))

theorem refinedRealSelfConvolution_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ refinedRealSelfConvolution f x :=
  integral_nonneg fun w => mul_nonneg (hf w) (hf (x-w))

theorem refinedRealSelfConvolution_even {f : ℝ → ℝ} (hf : Function.Even f) :
    Function.Even (refinedRealSelfConvolution f) := by
  intro x
  unfold refinedRealSelfConvolution
  calc
    _ = ∫ w, (fun v => f v*f (-x-v)) (0-w) :=
      (refined_real_reflect (fun v => f v*f (-x-v)) 0).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        simp only [zero_sub,hf w,show -x-(-w)=-(x-w) by ring,hf (x-w)]

/-- Pairing the integrands across the midpoint gives radial monotonicity of
the self-convolution, without differentiation of the kernel. -/
theorem refinedRealSelfConvolution_mono (f : ℝ →ᵇ ℝ) (hI : Integrable (f : ℝ → ℝ))
    (hmono : ∀ {x y}, |x| ≤ |y| → f y ≤ f x) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    refinedRealSelfConvolution f y ≤ refinedRealSelfConvolution f x := by
  let d := fun v => f v*(f (x-v)-f (y-v))
  have hdx := refined_self_convolution_integrable f hI x
  have hdy := refined_self_convolution_integrable f hI y
  have hd : Integrable d := by
    apply (hdx.sub hdy).congr
    exact Filter.Eventually.of_forall fun v => by
      change f v*f (x-v)-f v*f (y-v)=_
      simp only [d,mul_sub]
  have hpair (v : ℝ) : 0 ≤ d v+d (x+y-v) := by
    have he : d v+d (x+y-v)=
        (f v-f (x+y-v))*(f (x-v)-f (y-v)) := by
      dsimp only [d]
      rw [show x-(x+y-v)=-(y-v) by ring,show y-(x+y-v)=-(x-v) by ring]
      have hv (s : ℝ) : f (-s)=f s := le_antisymm (hmono (by rw [abs_neg])) (hmono (by rw [abs_neg]))
      rw [hv (x-v),hv (y-v)]
      ring
    rw [he]
    by_cases hv : v ≤ (x+y)/2
    · have hv₁ : |v| ≤ |x+y-v| := by
        apply sq_le_sq.mp
        nlinarith only [mul_nonneg (show 0 ≤ x+y by linarith) (show 0 ≤ x+y-2*v by linarith)]
      have hv₂ : |x-v| ≤ |y-v| := by
        apply sq_le_sq.mp
        nlinarith only [mul_nonneg (show 0 ≤ y-x by linarith) (show 0 ≤ x+y-2*v by linarith)]
      exact mul_nonneg (sub_nonneg.mpr (hmono hv₁)) (sub_nonneg.mpr (hmono hv₂))
    · have hv₁ : |x+y-v| ≤ |v| := by
        apply sq_le_sq.mp
        nlinarith only [mul_nonneg (show 0 ≤ x+y by linarith) (show 0 ≤ 2*v-(x+y) by linarith)]
      have hv₂ : |y-v| ≤ |x-v| := by
        apply sq_le_sq.mp
        nlinarith only [mul_nonneg (show 0 ≤ y-x by linarith) (show 0 ≤ 2*v-(x+y) by linarith)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hv₁)) (sub_nonpos.mpr (hmono hv₂))
  have h : 0 ≤ ∫ v, d v+d (x+y-v) := integral_nonneg hpair
  rw [integral_add hd (refined_real_reflect_integrable hd (x+y)),refined_real_reflect] at h
  have he : (∫ v, d v) = refinedRealSelfConvolution f x-refinedRealSelfConvolution f y := by
    simp only [d,mul_sub,refinedRealSelfConvolution]
    exact integral_sub hdx hdy
  linarith only [h,he]

end Favard
