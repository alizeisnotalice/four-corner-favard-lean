import Favard.RefinedMomentKernelAngular
import Favard.RefinedMomentReproduction

/-! One fixed Schwartz reproducer dilated to every angular scale. -/
noncomputable section
open MeasureTheory Set Complex FourierTransform
open scoped BoundedContinuousFunction SchwartzMap
namespace Favard

theorem refinedKernel_fourier_scale (f : ℝ → ℂ) {S : ℝ} (hS : 0 < S) (r : ℝ) :
    𝓕 (fun x => (S:ℂ)*f (S*x)) r = 𝓕 f (r/S) := by
  rw [refinedKernel_fourier_eq,refinedKernel_fourier_eq]
  let F := fun x => refinedKernelPhase (-(x*(r/S)))*f x
  have he (x : ℝ) : refinedKernelPhase (-(x*r))*((S:ℂ)*f (S*x)) =
      (S:ℂ)*F (S*x) := by
    dsimp only [F]
    rw [show S*x*(r/S)=x*r by field_simp]
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left F,abs_inv,abs_of_pos hS,Complex.real_smul,
    Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hS.ne'),one_mul]

/-- A scale-`4^b` reproducing kernel for both profiles that form the increment. -/
def refinedScaledReproducer (R : ℝ) (hR : 0 ≤ R) (b : ℕ) (x : ℝ) : ℝ :=
  (4:ℝ)^b * refinedReproducer (16*R) (mul_nonneg (by norm_num) hR) ((4:ℝ)^b*x)

theorem refinedScaledReproducer_continuous (R : ℝ) (hR : 0 ≤ R) (b : ℕ) :
    Continuous (refinedScaledReproducer R hR b) := by
  unfold refinedScaledReproducer
  exact continuous_const.mul ((refinedReproducer _ _).continuous.comp (continuous_const.mul continuous_id))

theorem refinedScaledReproducer_integrable (R : ℝ) (hR : 0 ≤ R) (b : ℕ) :
    Integrable (refinedScaledReproducer R hR b) :=
  (((refinedReproducer (16*R) (mul_nonneg (by norm_num) hR)).integrable).comp_mul_left'
    (R := (4:ℝ)^b) (by positivity)).const_mul _

theorem refinedScaledReproducer_one (R : ℝ) (hR : 0 ≤ R) (b : ℕ) {r : ℝ}
    (hr : |r| ≤ (4:ℝ)^b*16*R) :
    𝓕 (fun w => (refinedScaledReproducer R hR b w : ℂ)) r = 1 := by
  let S : ℝ := 4^b
  have hS : 0 < S := by dsimp [S]; positivity
  let F := fun w => (refinedReproducer (16*R) (mul_nonneg (by norm_num) hR) w : ℂ)
  have hf : (fun w => (refinedScaledReproducer R hR b w : ℂ)) =
      fun w => (S:ℂ)*F (S*w) := by
    funext w
    change ((S*refinedReproducer (16*R) (mul_nonneg (by norm_num) hR) (S*w) : ℝ):ℂ) =
      (S:ℂ)*F (S*w)
    rw [Complex.ofReal_mul]
  rw [hf,refinedKernel_fourier_scale F hS]
  have hh : |r/S| ≤ 16*R := by
    rw [abs_div,abs_of_pos hS, div_le_iff₀ hS]
    exact hr.trans_eq (by dsimp [S]; ring)
  exact refinedReproducer_one (16*R) (mul_nonneg (by norm_num) hR) hh

theorem refinedAngularProfile_scaled_reproduced (ψ : ℝ →ᵇ ℝ) {k : ℝ → ℂ}
    (hk : Measurable k) (hkI : Integrable k) (hInv : ∀ v, (ψ v : ℂ) = 𝓕⁻ k v)
    {R : ℝ} (hR : 0 ≤ R) (hkoff : ∀ ξ, R < |ξ| → k ξ = 0)
    {j b : ℕ} (hjb : j ≤ b+1) (z x : ℝ) :
    (∫ w, refinedScaledReproducer R hR b (z-w)*refinedAngularProfile ψ j w x) =
      refinedAngularProfile ψ j z x := by
  apply refinedAngularProfile_reproduced ψ hk hkI hInv hR hkoff
    (refinedScaledReproducer_continuous R hR b).measurable (refinedScaledReproducer_integrable R hR b)
  intro r hr
  apply refinedScaledReproducer_one
  apply hr.trans
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hjb)
      (by norm_num : (0:ℝ) ≤ 4)) hR
  exact he.trans_eq (by rw [pow_succ]; ring)

/-- The actual smoothed angular increment, prior to division by the local rate. -/
def refinedAngularIncrement (ψ : ℝ →ᵇ ℝ) (b : ℕ) (z x : ℝ) : ℝ :=
  refinedAngularProfile ψ (b+1) z x-refinedAngularProfile ψ b z x

theorem refinedAngularIncrement_reproduced (ψ : ℝ →ᵇ ℝ) {k : ℝ → ℂ}
    (hk : Measurable k) (hkI : Integrable k) (hInv : ∀ v, (ψ v : ℂ) = 𝓕⁻ k v)
    {R : ℝ} (hR : 0 ≤ R) (hkoff : ∀ ξ, R < |ξ| → k ξ = 0)
    (b : ℕ) (z x : ℝ) :
    (∫ w, refinedScaledReproducer R hR b (z-w)*refinedAngularIncrement ψ b w x) =
      refinedAngularIncrement ψ b z x := by
  let K := refinedScaledReproducer R hR b
  have hKI : Integrable (fun w => K (z-w)) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      ((refinedScaledReproducer_integrable R hR b).comp_add_left z).comp_mul_left' (R := -1) (by norm_num)
  have hKM : Measurable (fun w => K (z-w)) :=
    (refinedScaledReproducer_continuous R hR b).measurable.comp (measurable_const.sub measurable_id)
  have hI (j : ℕ) : Integrable (fun w => K (z-w)*refinedAngularProfile ψ j w x) := by
    refine (hKI.norm.const_mul ((4:ℝ)^j*‖ψ‖)).mono'
      (hKM.mul (refinedAngularProfile_continuous ψ j x).measurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun w => by
      change ‖K (z-w)*refinedAngularProfile ψ j w x‖ ≤
        (4:ℝ)^j*‖ψ‖*‖K (z-w)‖
      rw [norm_mul,mul_comm ‖K (z-w)‖]
      exact mul_le_mul_of_nonneg_right (refinedAngularProfile_norm_le ψ j w x) (norm_nonneg _)
  unfold refinedAngularIncrement
  simp only [mul_sub]
  rw [integral_sub (hI (b+1)) (hI b),
    refinedAngularProfile_scaled_reproduced ψ hk hkI hInv hR hkoff (le_refl (b+1)),
    refinedAngularProfile_scaled_reproduced ψ hk hkI hInv hR hkoff (by omega : b ≤ b+1)]

end Favard
