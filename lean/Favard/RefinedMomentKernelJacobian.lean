import Favard.RefinedMomentKernelConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The angular shell change of variables as exact affine section integrations. -/
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Favard

/-- For positive frequencies `ξ≥A`, the change from `(ξ,z)` to
`(ξ-ξz,ξz)` costs at most `1/A`. The proof uses the affine substitution
in each angular section and integrates the full resulting convolution. -/
theorem refined_spectral_shell_jacobian (f g : ℝ →ᵇ ℝ)
    (hfi : Integrable (f : ℝ → ℝ)) (hgi : Integrable (g : ℝ → ℝ))
    (hf₀ : ∀ u, 0 ≤ f u) (hg₀ : ∀ u, 0 ≤ g u)
    {A B a b : ℝ} (hA : 0 < A) (hab : a ≤ b) :
    (∫ ξ in Ioc A B, ∫ z in Ioc a b, f ((1-z)*ξ)*g (z*ξ)) ≤
      A⁻¹*((∫ u, f u)*(∫ v, g v)) := by
  let C := ContinuousLinearMap.mul ℝ ℝ
  let H : ℝ → ℝ := MeasureTheory.convolution g f C volume
  have hH (ξ : ℝ) : H ξ = ∫ y, g y*f (ξ-y) := rfl
  have hH₀ (ξ : ℝ) : 0 ≤ H ξ :=
    integral_nonneg (fun y => mul_nonneg (hg₀ y) (hf₀ (ξ-y)))
  have hHI : Integrable H := hgi.integrable_convolution C hfi
  have hsec (ξ : ℝ) (hξ : A ≤ ξ) :
      (∫ z in Ioc a b, f ((1-z)*ξ)*g (z*ξ)) ≤ A⁻¹*H ξ := by
    have hξ₀ := hA.trans_le hξ
    let F := fun y => g y*f (ξ-y)
    have hF : Integrable F := hgi.mul_bdd
      ((f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (c := ‖f‖) (Filter.Eventually.of_forall fun y => f.norm_coe_le_norm (ξ-y))
    have he (z : ℝ) : f ((1-z)*ξ)*g (z*ξ) = F (ξ*z) := by
      dsimp only [F]
      rw [show (1-z)*ξ=ξ-ξ*z by ring,mul_comm z ξ,mul_comm]
    simp_rw [he]
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_mul_left F hξ₀.ne',
      intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hξ₀.le),smul_eq_mul]
    have hs : (∫ y in Ioc (ξ*a) (ξ*b), F y) ≤ H ξ :=
      setIntegral_le_integral hF (Filter.Eventually.of_forall fun y => mul_nonneg (hg₀ y) (hf₀ (ξ-y)))
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hA hξ) (hH₀ ξ))
  have hI : IntegrableOn (fun ξ => A⁻¹ * H ξ) (Ioc A B) := (hHI.const_mul _).integrableOn
  have hpos : ∀ ξ : ℝ, 0 ≤ ∫ z in Ioc a b, f ((1-z)*ξ)*g (z*ξ) :=
    fun ξ => integral_nonneg fun z => mul_nonneg (hf₀ _) (hg₀ _)
  calc
    _ ≤ ∫ ξ in Ioc A B, A⁻¹*H ξ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall hpos) hI
      ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ => hsec ξ hξ.1.le)
    _ ≤ ∫ ξ, A⁻¹*H ξ :=
      setIntegral_le_integral (hHI.const_mul _) (Filter.Eventually.of_forall fun ξ => mul_nonneg (by positivity) (hH₀ ξ))
    _ = _ := by
      rw [integral_const_mul,show (∫ ξ, H ξ) = (∫ v, g v)*(∫ u, f u) from integral_convolution C hgi hfi,
        mul_comm (∫ v, g v)]

end Favard
