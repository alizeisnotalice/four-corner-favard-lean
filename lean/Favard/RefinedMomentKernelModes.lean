import Favard.RefinedMomentKernelFourier

/-! Reproduction of affine inverse Fourier integrals by Fourier cutoffs. -/
noncomputable section
open MeasureTheory Complex FourierTransform
namespace Favard

theorem refinedKernel_fourier_eq (k : ℝ → ℂ) (a : ℝ) :
    𝓕 k a = ∫ v, refinedKernelPhase (-(v*a)) * k v := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp [refinedKernelPhase,mul_assoc,smul_eq_mul]

private theorem refined_integral_reflect (f : ℝ → ℂ) (z : ℝ) :
    (∫ w, f (z-w)) = ∫ w, f w := by
  calc
    _ = ∫ w, (fun u => f (z+u)) ((-1:ℝ)*w) := by simp [sub_eq_add_neg]
    _ = ∫ w, f (z+w) := by rw [Measure.integral_comp_mul_left (fun u => f (z+u)) (-1)]; norm_num
    _ = _ := integral_add_left_eq_self f z

/-- The exact action of real-line convolution on a single positive-frequency mode. -/
theorem refined_reproduce_mode (K : ℝ → ℂ) (z r x : ℝ) :
    (∫ w, K (z-w) * refinedKernelPhase (r*w+x)) =
      refinedKernelPhase (r*z+x)*𝓕 K r := by
  calc
    _ = ∫ v, K (z-(z-v)) * refinedKernelPhase (r*(z-v)+x) :=
      (refined_integral_reflect (fun w => K (z-w)*refinedKernelPhase (r*w+x)) z).symm
    _ = ∫ v, refinedKernelPhase (r*z+x)*(refinedKernelPhase (-(v*r))*K v) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        change K (z-(z-v))*refinedKernelPhase (r*(z-v)+x) =
          refinedKernelPhase (r*z+x)*(refinedKernelPhase (-(v*r))*K v)
        rw [show z-(z-v)=v by ring,show r*(z-v)+x=(r*z+x)+(-(v*r)) by ring,
          refinedKernelPhase_add]
        ring
    _ = _ := by rw [integral_const_mul, ← refinedKernel_fourier_eq]

/-- An affine reparametrization of an inverse Fourier integral is reproduced
by any integrable convolution kernel whose Fourier multiplier is one on
the transformed frequency window. -/
theorem refined_reproduce_inverse_affine {k K ψ : ℝ → ℂ}
    (hk : Measurable k) (hkI : Integrable k) (hK : Measurable K) (hKI : Integrable K)
    (hInv : ∀ v, ψ v = 𝓕⁻ k v)
    {R a : ℝ} (hkoff : ∀ ξ, R < |ξ| → k ξ = 0)
    (hPlateau : ∀ r, |r| ≤ R*|a| → 𝓕 K r = 1) (z x : ℝ) :
    (∫ w, K (z-w)*ψ (x+a*w)) = ψ (x+a*z) := by
  let G := fun p : ℝ × ℝ => K (z-p.1)*k p.2*refinedKernelPhase (p.2*(x+a*p.1))
  have hKz : Integrable (fun w => K (z-w)) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      (hKI.comp_add_left z).comp_mul_left' (R := -1) (by norm_num)
  have hG₀ : Measurable G := ((hK.comp (by fun_prop)).mul (hk.comp measurable_snd)).mul
    (refinedKernelPhase_continuous.measurable.comp (by fun_prop))
  have hG : Integrable G ((volume : Measure ℝ).prod volume) :=
    (hKz.norm.mul_prod hkI.norm).mono' hG₀.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simp [G])
  calc
    _ = ∫ w, ∫ ξ, G (w,ξ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        change K (z-w)*ψ (x+a*w) = ∫ ξ, G (w,ξ)
        rw [hInv,refinedKernel_fourierInv_eq,← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ξ => by dsimp [G]; ring
    _ = ∫ ξ, ∫ w, G (w,ξ) := integral_integral_swap (f := fun w ξ => G (w,ξ)) hG
    _ = _ := by
      rw [hInv,refinedKernel_fourierInv_eq]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        change (∫ w, G (w,ξ)) = refinedKernelPhase (ξ*(x+a*z))*k ξ
        by_cases hξ : |ξ| ≤ R
        · have he (w : ℝ) : G (w,ξ) =
              k ξ*(K (z-w)*refinedKernelPhase ((ξ*a)*w+ξ*x)) := by
            dsimp only [G]
            rw [show ξ*(x+a*w)=(ξ*a)*w+ξ*x by ring]
            ring
          simp_rw [he,integral_const_mul,refined_reproduce_mode]
          rw [hPlateau (ξ*a) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hξ (abs_nonneg a)),
            mul_one,show ξ*a*z+ξ*x=ξ*(x+a*z) by ring,mul_comm]
        · simp [G,hkoff ξ (lt_of_not_ge hξ)]

end Favard
