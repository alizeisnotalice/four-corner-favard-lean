import Favard.RefinedMomentSmoothCompare
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The inverse Fourier representation of the smoothed projected difference law. -/
noncomputable section
open MeasureTheory Set Complex FourierTransform
open scoped BoundedContinuousFunction ComplexConjugate SchwartzMap
namespace Favard

/-- The positive Fourier phase, with the standard real-line normalization. -/
def refinedKernelPhase (x : ℝ) : ℂ := Complex.exp ((↑(2*Real.pi*x):ℂ)*I)

theorem refinedKernelPhase_continuous : Continuous refinedKernelPhase := by
  unfold refinedKernelPhase
  fun_prop

@[simp] theorem refinedKernelPhase_norm (x : ℝ) : ‖refinedKernelPhase x‖ = 1 := by
  simp [refinedKernelPhase,Complex.norm_exp]

theorem refinedKernelPhase_add (x y : ℝ) :
    refinedKernelPhase (x+y) = refinedKernelPhase x * refinedKernelPhase y := by
  unfold refinedKernelPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem refinedKernelPhase_neg (x : ℝ) : refinedKernelPhase (-x) = conj (refinedKernelPhase x) := by
  unfold refinedKernelPhase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- The characteristic function of the actual infinite normalized projection. -/
def refinedProjectedChar (t ξ : ℝ) : ℂ := ∫ x, refinedKernelPhase (ξ*x) ∂projectionLaw t

/-- The real nonnegative transform of the self-difference law. -/
def refinedDiffMultiplier (t ξ : ℝ) : ℝ := ‖refinedProjectedChar t ξ‖^2

theorem refinedDiffMultiplier_continuous (t : ℝ) : Continuous (refinedDiffMultiplier t) := by
  have h : Continuous (refinedProjectedChar t) := by
    unfold refinedProjectedChar
    apply continuous_of_dominated (bound := fun _ => 1)
    · exact fun ξ => (refinedKernelPhase_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · exact fun ξ => Filter.Eventually.of_forall fun x => (refinedKernelPhase_norm (ξ*x)).le
    · exact integrable_const 1
    · exact Filter.Eventually.of_forall fun x => refinedKernelPhase_continuous.comp (continuous_id.mul continuous_const)
  exact h.norm.pow 2

theorem refinedDiffMultiplier_nonneg (t ξ : ℝ) : 0 ≤ refinedDiffMultiplier t ξ := sq_nonneg _

theorem refinedDiffMultiplier_le_one (t ξ : ℝ) : refinedDiffMultiplier t ξ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ:=projectionLaw t) (f:=fun x => refinedKernelPhase (ξ*x))
    (C:=1) (Filter.Eventually.of_forall fun x => (refinedKernelPhase_norm (ξ*x)).le)
  unfold refinedDiffMultiplier refinedProjectedChar
  calc
    _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa only [probReal_univ,one_mul] using h) 2
    _ = 1 := by norm_num

theorem refinedDiffMultiplier_eq_integral (t ξ : ℝ) :
    (refinedDiffMultiplier t ξ : ℂ) =
      ∫ p : ℝ × ℝ, refinedKernelPhase (ξ*(p.1-p.2)) ∂(projectionLaw t).prod (projectionLaw t) := by
  simp_rw [mul_sub, sub_eq_add_neg,refinedKernelPhase_add,refinedKernelPhase_neg]
  calc
    _ = refinedProjectedChar t ξ * conj (refinedProjectedChar t ξ) :=
      by simpa only [refinedDiffMultiplier,Complex.ofReal_pow] using
        (Complex.mul_conj' (refinedProjectedChar t ξ)).symm
    _ = _ := by
      unfold refinedProjectedChar
      rw [← integral_conj]
      exact (integral_prod_mul (fun v : ℝ => refinedKernelPhase (ξ*v)) (fun v : ℝ => conj (refinedKernelPhase (ξ*v)))).symm

/-- Inverse Fourier formula in terms of the positive phase and multiplication. -/
theorem refinedKernel_fourierInv_eq (k : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ k x = ∫ ξ, refinedKernelPhase (ξ*x) * k ξ := by
  rw [Real.fourierInv_eq' (f := k)]
  simp [refinedKernelPhase,mul_assoc,mul_left_comm,mul_comm,smul_eq_mul]

/-- Fourier inversion with a scaled input and no missing Jacobian factors. -/
private theorem refinedKernel_inverse_scale (k : ℝ → ℂ) {S : ℝ} (hS : 0 < S) (x : ℝ) :
    (S:ℂ)*(∫ ξ, refinedKernelPhase (ξ*(S*x))*k ξ) =
      ∫ ξ, refinedKernelPhase (ξ*x)*k (ξ/S) := by
  let F := fun ξ => refinedKernelPhase (ξ*(S*x))*k ξ
  have he (ξ : ℝ) : F (S⁻¹*ξ) = refinedKernelPhase (ξ*x)*k (ξ/S) := by
    dsimp only [F]
    rw [show S⁻¹*ξ*(S*x)=ξ*x by field_simp, show S⁻¹*ξ=ξ/S by ring]
  simp_rw [← he]
  rw [Measure.integral_comp_mul_left F, inv_inv,abs_of_pos hS]
  rfl

/-- Exact inverse Fourier formula for the real profile against the infinite law.
The multiplier is the square of the characteristic-function norm of that law. -/
theorem refinedSmoothProfile_inverse (ψ : ℝ →ᵇ ℝ) {k : ℝ → ℂ} (hk : Measurable k)
    (hkI : Integrable k) (hInv : ∀ x, (ψ x : ℂ) = 𝓕⁻ k x) (j : ℕ) (t x : ℝ) :
    (refinedSmoothProfile ψ j t x : ℂ) =
      ∫ ξ, refinedKernelPhase (ξ*x)*(refinedDiffMultiplier t ξ : ℂ)*k (ξ/(4:ℝ)^j) := by
  let S : ℝ := 4^j
  have hS : 0 < S := by dsimp [S]; positivity
  let μ := (projectionLaw t).prod (projectionLaw t)
  let Y := fun p : ℝ × ℝ => x+p.1-p.2
  let F := fun p : (ℝ × ℝ) × ℝ => refinedKernelPhase (p.2 * Y p.1)*k (p.2/S)
  have hkScale : Integrable (fun y => k (y/S)) := by
    simpa only [div_eq_inv_mul] using hkI.comp_mul_left' (inv_ne_zero hS.ne')
  have hF₀ : Measurable F := (refinedKernelPhase_continuous.measurable.comp (by dsimp [Y]; fun_prop)).mul
    (hk.comp (by fun_prop))
  have hF : Integrable F (μ.prod volume) :=
    (hkScale.norm.comp_snd μ).mono' hF₀.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simp [F])
  change (↑(∫ p : ℝ × ℝ, S*ψ (S*Y p) ∂μ) : ℂ) = _
  have hc : (↑(∫ p : ℝ × ℝ, S*ψ (S*Y p) ∂μ) : ℂ) =
      ∫ p : ℝ × ℝ, (↑(S*ψ (S*Y p)):ℂ) ∂μ :=
    (Complex.ofRealLI.integral_comp_comm (fun p : ℝ × ℝ => S*ψ (S*Y p))).symm
  rw [hc]
  calc
    _ = ∫ p : ℝ × ℝ, ∫ ξ, F (p,ξ) ∂volume ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        change (↑(S*ψ (S*Y p)):ℂ) = _
        rw [Complex.ofReal_mul,hInv,refinedKernel_fourierInv_eq,
          refinedKernel_inverse_scale k hS (Y p)]
    _ = ∫ ξ, ∫ p : ℝ × ℝ, F (p,ξ) ∂μ :=
      integral_integral_swap (f := fun p ξ => F (p,ξ)) hF
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        have h (p : ℝ × ℝ) : F (p,ξ) =
            (refinedKernelPhase (ξ*x)*k (ξ/S))*refinedKernelPhase (ξ*(p.1-p.2)) := by
          dsimp only [F,Y]
          rw [show ξ*(x+p.1-p.2)=ξ*x+ξ*(p.1-p.2) by ring,refinedKernelPhase_add]
          ring
        change (∫ p, F (p,ξ) ∂μ) = _
        simp_rw [h,integral_const_mul]
        rw [show (∫ p : ℝ × ℝ, refinedKernelPhase (ξ*(p.1-p.2)) ∂μ) =
          (refinedDiffMultiplier t ξ : ℂ) from (refinedDiffMultiplier_eq_integral t ξ).symm]
        dsimp [S]
        ring

end Favard
