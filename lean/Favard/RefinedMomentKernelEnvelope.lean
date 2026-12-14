import Favard.RefinedMomentKernelScaled
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Uniform integrable majorants for the dilated angular reproducer. -/
noncomputable section
open MeasureTheory SchwartzMap
open scoped SchwartzMap
namespace Favard

private abbrev reproducerBase (R : ℝ) (hR : 0 ≤ R) :=
  refinedReproducer (16*R) (mul_nonneg (by norm_num) hR)

private def reproducerBound (R : ℝ) (hR : 0 ≤ R) (m : ℕ) : ℝ :=
  (2:ℝ)^m*max (SchwartzMap.seminorm ℝ 0 0 (reproducerBase R hR))
    (SchwartzMap.seminorm ℝ m 0 (reproducerBase R hR))

private theorem reproducerBound_nonneg (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    0 ≤ reproducerBound R hR m :=
  mul_nonneg (by positivity) (le_trans (apply_nonneg _ _) (le_max_left _ _))

private theorem reproducerBase_bound (R : ℝ) (hR : 0 ≤ R) (m : ℕ) (x : ℝ) :
    |reproducerBase R hR x| * (1+|x|)^m ≤ reproducerBound R hR m := by
  let f := reproducerBase R hR
  by_cases hx : |x| ≤ 1
  · have hp : (1+|x|)^m ≤ (2:ℝ)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    unfold reproducerBound
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((SchwartzMap.norm_le_seminorm ℝ f x).trans (le_max_left _ _)) (by positivity))
  · have hp : (1+|x|)^m ≤ (2*|x|)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hx]) _
    unfold reproducerBound
    refine (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ?_
    rw [mul_pow,show |reproducerBase R hR x| * (2^m*|x|^m) =
      2^m*(|x|^m*|reproducerBase R hR x|) by ring]
    exact mul_le_mul_of_nonneg_left
      ((SchwartzMap.norm_pow_mul_le_seminorm ℝ f m x).trans (le_max_right _ _)) (by positivity)

private def reproducerEnvelopeBase (R : ℝ) (hR : 0 ≤ R) (m : ℕ) (x : ℝ) : ℝ :=
  (2:ℝ)^m*reproducerBound R hR m/(1+|x|)^m

/-- A common weight for all centers within one scale unit of `z₀`. -/
def refinedReproducerWeight (R : ℝ) (hR : 0 ≤ R) (b m : ℕ) (z₀ w : ℝ) : ℝ :=
  (4:ℝ)^b*reproducerEnvelopeBase R hR m ((4:ℝ)^b*(w-z₀))

theorem refinedReproducerWeight_nonneg (R : ℝ) (hR : 0 ≤ R) (b m : ℕ) (z₀ w : ℝ) :
    0 ≤ refinedReproducerWeight R hR b m z₀ w := by
  unfold refinedReproducerWeight reproducerEnvelopeBase
  have h := reproducerBound_nonneg R hR m
  positivity

theorem refinedReproducerWeight_continuous (R : ℝ) (hR : 0 ≤ R) (b m : ℕ) (z₀ : ℝ) :
    Continuous (refinedReproducerWeight R hR b m z₀) := by
  unfold refinedReproducerWeight reproducerEnvelopeBase
  apply continuous_const.mul
  have hc : Continuous (fun w : ℝ => 1+|(4:ℝ)^b*(w-z₀)|) :=
    continuous_const.add (continuous_abs.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  exact continuous_const.div (hc.pow m) (fun w => pow_ne_zero _ (by positivity))

theorem refinedScaledReproducer_le_weight (R : ℝ) (hR : 0 ≤ R) (b m : ℕ) {z z₀ w : ℝ}
    (hBin : |(4:ℝ)^b*(z-z₀)| ≤ 1) :
    |refinedScaledReproducer R hR b (z-w)| ≤ refinedReproducerWeight R hR b m z₀ w := by
  let S : ℝ := 4^b
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have htri : |S*(w-z₀)| ≤ |S*(z-w)|+1 := by
    have he := abs_sub (S*(z-z₀)) (S*(z-w))
    rw [show S*(z-z₀)-S*(z-w)=S*(w-z₀) by ring] at he
    linarith only [he,hBin]
  have hp : (1+|S*(w-z₀)|)^m ≤ (2*(1+|S*(z-w)|))^m :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg (S*(z-w))]) _
  change |S*reproducerBase R hR (S*(z-w))| ≤ S*((2:ℝ)^m*reproducerBound R hR m/(1+|S*(w-z₀)|)^m)
  rw [abs_mul,abs_of_nonneg hS,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (1+|S*(w-z₀)|)^m)).mpr
  calc
    _ ≤ S*|reproducerBase R hR (S*(z-w))| * (2*(1+|S*(z-w)|))^m :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hS (abs_nonneg _))
    _ = S*(2:ℝ)^m*(|reproducerBase R hR (S*(z-w))| * (1+|S*(z-w)|)^m) := by rw [mul_pow]; ring
    _ ≤ S*(2:ℝ)^m*reproducerBound R hR m :=
      mul_le_mul_of_nonneg_left (reproducerBase_bound R hR m (S*(z-w))) (by positivity)
    _ = _ := by ring

private theorem reproducerEnvelopeBase_integrable (R : ℝ) (hR : 0 ≤ R) {m : ℕ} (hm : 1 < m) :
    Integrable (reproducerEnvelopeBase R hR m) := by
  have he : (Module.finrank ℝ ℝ : ℝ) < (m:ℝ) := by
    rw [Module.finrank_self,Nat.cast_one]
    exact_mod_cast hm
  have h := integrable_one_add_norm (μ := volume) (E := ℝ) he
  have h' (x : ℝ) : (1+‖x‖)^(-(m:ℝ)) = ((1+|x|)^m)⁻¹ := by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
  simp_rw [h'] at h
  change Integrable (fun x => (2:ℝ)^m*reproducerBound R hR m/(1+|x|)^m)
  simpa only [div_eq_mul_inv] using
    h.const_mul ((2:ℝ)^m*reproducerBound R hR m)

theorem refinedReproducerWeight_integrable (R : ℝ) (hR : 0 ≤ R) (b : ℕ) {m : ℕ} (hm : 1 < m)
    (z₀ : ℝ) : Integrable (refinedReproducerWeight R hR b m z₀) :=
  ((((reproducerEnvelopeBase_integrable R hR hm).comp_mul_left'
    (R := (4:ℝ)^b) (by positivity)).comp_sub_right z₀).const_mul _)

theorem refinedReproducerWeight_integral (R : ℝ) (hR : 0 ≤ R) (b m : ℕ) (z₀ : ℝ) :
    (∫ w, refinedReproducerWeight R hR b m z₀ w) = ∫ w, reproducerEnvelopeBase R hR m w := by
  let S : ℝ := 4^b
  have hS : 0 < S := by dsimp [S]; positivity
  let F := reproducerEnvelopeBase R hR m
  change (∫ w, S*F (S*(w-z₀))) = ∫ w, F w
  rw [integral_const_mul,integral_sub_right_eq_self (fun w => F (S*w)) z₀,
    Measure.integral_comp_mul_left F S,abs_inv,abs_of_pos hS,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hS.ne',one_mul]

/-- The explicit decay of the reproducer envelope, with a single coefficient
independent of both the center and the scale. -/
theorem refinedReproducerWeight_normalize (R : ℝ) (hR : 0 ≤ R) (b n : ℕ) (z w : ℝ) :
    refinedReproducerWeight R hR b n z w =
      refinedReproducerWeight R hR 0 n 0 0 *
        ((4:ℝ)^b/(1+|(4:ℝ)^b*(w-z)|)^n) := by
  simp only [refinedReproducerWeight,reproducerEnvelopeBase,pow_zero,sub_self,mul_zero,
    one_mul,abs_zero,add_zero,one_pow,div_one]
  ring

end Favard
