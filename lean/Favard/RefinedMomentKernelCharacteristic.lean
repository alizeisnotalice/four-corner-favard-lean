import Favard.RefinedMomentKernelFourier
import Favard.RefinedMomentPeriodGain

/-! The exact first-digit multiplier and its finite powers. -/
noncomputable section
open MeasureTheory Finset Complex
open scoped ENNReal
namespace Favard

/-- First-digit identity for the characteristic function of the infinite law. -/
theorem refinedProjectedChar_step {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    refinedProjectedChar t ξ =
      (((1+refinedKernelPhase (ξ*normShift t/4))*
        (1+refinedKernelPhase (ξ*(3-normShift t)/4)))/4)*refinedProjectedChar t (ξ/4) := by
  let μ := projectionLaw t
  let F := fun y => refinedKernelPhase (ξ*y)
  let M (i : ℕ) := μ.map (prefixMap 1 i t)
  have hμ : μ = (4:ℝ≥0∞)⁻¹ • ∑ i ∈ range 4,M i := by
    simpa only [pow_one] using projectionLaw_prefix_mixture 1 ht
  have hF : Continuous F := refinedKernelPhase_continuous.comp (continuous_const.mul continuous_id)
  have hi (i : ℕ) : Integrable F (M i) := by
    haveI : IsProbabilityMeasure (M i) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_prefixMap 1 i t).aemeasurable).mpr (by infer_instance)
    exact Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => (refinedKernelPhase_norm _).le)
  have hterm (i : ℕ) : (∫ y, F y ∂M i) =
      refinedKernelPhase (ξ*prefixStart 1 i t)*refinedProjectedChar t (ξ/4) := by
    change (∫ y, F y ∂μ.map (prefixMap 1 i t)) = _
    rw [integral_map (measurable_prefixMap 1 i t).aemeasurable hF.aestronglyMeasurable]
    change (∫ y, refinedKernelPhase (ξ*(prefixStart 1 i t+y/(4:ℝ)^1)) ∂μ) = _
    simp_rw [pow_one,show ∀ y : ℝ, ξ*(prefixStart 1 i t+y/4) =
      ξ*prefixStart 1 i t+(ξ/4)*y from fun y => by ring,refinedKernelPhase_add,integral_const_mul]
    rfl
  change (∫ y, F y ∂μ) = _
  rw [hμ,integral_smul_measure,integral_finsetSum_measure (fun i _ => hi i)]
  simp_rw [hterm,←sum_mul]
  norm_num [ENNReal.toReal_inv,Complex.real_smul,sum_range_succ,prefixStart,prefixShift,
    show refinedKernelPhase 0=1 by simp [refinedKernelPhase]]
  rw [show ξ*(3/4)=ξ*(normShift t/4)+ξ*((3-normShift t)/4) by ring,refinedKernelPhase_add]
  ring_nf

private theorem refinedKernelPhase_pair_norm (v : ℝ) :
    ‖1+refinedKernelPhase v‖^2 = 4*(Real.cos (Real.pi*v))^2 := by
  have h := refinedKernelPhase_norm v
  have hNorm : ‖refinedKernelPhase v‖^2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm,Complex.normSq_apply] at hNorm
  have hRe : (refinedKernelPhase v).re = Real.cos (2*Real.pi*v) := by
    simp [refinedKernelPhase,Complex.exp_re]
  have hb : (refinedKernelPhase v).re = 2*(Real.cos (Real.pi*v))^2-1 := by
    rw [hRe,show 2*Real.pi*v=2*(Real.pi*v) by ring,Real.cos_two_mul]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
  nlinarith only [hNorm,hb]

theorem refinedDiffMultiplier_step {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    refinedDiffMultiplier t ξ =
      (Real.cos (Real.pi*(ξ*normShift t/4)))^2*
      (Real.cos (Real.pi*(ξ*(3-normShift t)/4)))^2*
      refinedDiffMultiplier t (ξ/4) := by
  unfold refinedDiffMultiplier
  rw [refinedProjectedChar_step ht, norm_mul,norm_div,norm_mul,mul_pow,div_pow,mul_pow,
    refinedKernelPhase_pair_norm,refinedKernelPhase_pair_norm]
  rw [show ‖(4:ℂ)‖=4 by norm_num]
  ring

/-- Periodic finite upper envelope for the indicated one-dimensional factor. -/
def refinedFinitePowerEnvelope (n : ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ range n, refinedSpectrumWeight (2*Real.pi*((4:ℝ)^j*(3*y/(4:ℝ)^n)))

private theorem refinedSpectrumWeight_lb (v : ℝ) :
    ((Real.cos (v/2))^2)^(5/2:ℝ) ≤ refinedSpectrumWeight v := by
  apply refinedSpectrumPoly_ge _ (sq_nonneg _)
  have hp := Real.cos_le_one (v/2)
  have hm := Real.neg_one_le_cos (v/2)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1+Real.cos (v/2) by linarith)]

private theorem refinedSpectrumWeight_nonneg (v : ℝ) : 0 ≤ refinedSpectrumWeight v :=
  (Real.rpow_nonneg (sq_nonneg _) _).trans (refinedSpectrumWeight_lb v)

theorem refinedFinitePowerEnvelope_nonneg (n : ℕ) (y : ℝ) : 0 ≤ refinedFinitePowerEnvelope n y :=
  prod_nonneg fun _ _ => refinedSpectrumWeight_nonneg _

set_option maxHeartbeats 800000 in
private theorem refinedFinitePowerEnvelope_succ (n : ℕ) (y : ℝ) :
    refinedFinitePowerEnvelope (n+1) y =
      refinedFinitePowerEnvelope n (y/4)*refinedSpectrumWeight (2*Real.pi*(3*y/4)) := by
  unfold refinedFinitePowerEnvelope
  rw [prod_range_succ]
  have h₄ : (4:ℝ)^n ≠ 0 := by positivity
  rw [show (4:ℝ)^n*(3*y/(4:ℝ)^(n+1))=3*y/4 by rw [pow_succ]; field_simp [h₄]]
  refine congrArg (fun r => r * refinedSpectrumWeight (2*Real.pi*(3*y/4))) (prod_congr rfl ?_)
  intro j _
  rw [show 3*y/(4:ℝ)^(n+1)=3*(y/4)/(4:ℝ)^n by rw [pow_succ]; field_simp [h₄]]

private theorem refinedSpectrumWeight_step (y : ℝ) :
    ((Real.cos (Real.pi*(3*y/4)))^2)^(5/2:ℝ) ≤ refinedSpectrumWeight (2*Real.pi*(3*y/4)) := by
  simpa only [show 2*Real.pi*(3*y/4)/2=Real.pi*(3*y/4) by ring] using
    refinedSpectrumWeight_lb (2*Real.pi*(3*y/4))

/-- Real power (5/2) of the actual infinite difference multiplier is bounded
by the product of the two finite periodic one-dimensional envelopes. -/
theorem refinedDiffMultiplier_power_envelope {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (ξ : ℝ) :
    refinedDiffMultiplier t ξ^(5/2:ℝ) ≤
      refinedFinitePowerEnvelope n ((1-t/(1+t))*ξ)*refinedFinitePowerEnvelope n ((t/(1+t))*ξ) := by
  induction n generalizing ξ with
  | zero =>
    unfold refinedFinitePowerEnvelope
    simp only [range_zero,prod_empty,mul_one]
    exact Real.rpow_le_one (refinedDiffMultiplier_nonneg t ξ) (refinedDiffMultiplier_le_one t ξ) (by norm_num)
  | succ n ih =>
    let z := t/(1+t)
    let x := (1-z)*ξ
    let y := z*ξ
    have hx : ξ*(3-normShift t)/4=3*x/4 := by
      unfold normShift
      dsimp [x,z]
      ring
    have hy : ξ*normShift t/4=3*y/4 := by
      unfold normShift
      dsimp [y,z]
      ring
    have hpow (r : ℝ) : 0 ≤ ((Real.cos (Real.pi*(3*r/4)))^2)^(5/2:ℝ) :=
      Real.rpow_nonneg (sq_nonneg _) _
    rw [refinedDiffMultiplier_step ht,hx,hy,Real.mul_rpow (by positivity : 0 ≤ (Real.cos (Real.pi*(3*y/4)))^2*
      (Real.cos (Real.pi*(3*x/4)))^2) (refinedDiffMultiplier_nonneg t (ξ/4)),
      Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
    change _ ≤ refinedFinitePowerEnvelope (n+1) x * refinedFinitePowerEnvelope (n+1) y
    rw [refinedFinitePowerEnvelope_succ,refinedFinitePowerEnvelope_succ]
    have hI : refinedDiffMultiplier t (ξ/4)^(5/2:ℝ) ≤
      refinedFinitePowerEnvelope n (x/4)*refinedFinitePowerEnvelope n (y/4) := by
      simpa only [x,y,z, mul_div_assoc] using ih (ξ/4)
    have hb := mul_le_mul (refinedSpectrumWeight_step y) (refinedSpectrumWeight_step x)
      (hpow x) (refinedSpectrumWeight_nonneg _)
    have hc := mul_le_mul hb hI (Real.rpow_nonneg (refinedDiffMultiplier_nonneg t _) _)
      (mul_nonneg (refinedSpectrumWeight_nonneg _) (refinedSpectrumWeight_nonneg _))
    exact hc.trans_eq (by ring)

end Favard
