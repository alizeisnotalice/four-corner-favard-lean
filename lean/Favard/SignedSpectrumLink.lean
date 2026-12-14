import Favard.SignedSpectrumChart
import Favard.SignedSpectrumFreeze
import Favard.SignedTripleTests
import Mathlib.Algebra.BigOperators.Expect

/-! Identify the finite mean of the frozen spatial tests with the integral
estimated by Fourier cancellation. -/
noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators
namespace Favard.TripleGeometry

private theorem residualPulse_measurable (e : Bool) (p : ℝ) : Measurable (signedResidualPulse e p) := by
  have h (a b : ℝ) : Measurable (changeBand a b) := measurable_const.indicator measurableSet_Ioc
  cases e
  · exact (h _ _).sub ((h _ _).add (h _ _))
  · exact (h _ _).add ((h _ _).add (h _ _))

private theorem tailWeight_eq_inv_card (i j k : ℕ) :
    signedTailWeight i j k = (Fintype.card (SignedTailSample i j k) : ℝ)⁻¹ := by
  have h := signedTailWeight_sum i j k
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hn : (Fintype.card (SignedTailSample i j k) : ℝ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    norm_num at h
  apply mul_left_cancel₀ hn
  rw [h,mul_inv_cancel₀ hn]

/-- The actual finite tail mean of the weighted frozen test in (6) agrees
with the phase-sensitive integral in (8), up to the frozen weight and T. -/
theorem signedChartFrozen_expect (b k : ℕ) (g q d : ℝ) (x y : Axis)
    (hdq : d/q = (4:ℝ)^b) (w : ℝ → ℝ) (e₁ e₂ e₃ : Bool) :
    (𝔼 t : SignedTailSample b b (k+b),
      ∫ v, signedChartFrozenTest g q d x y (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v ∂signedUnitSquare) =
      (w (zZero g x y)/S g x y/(4:ℝ)^b)*
        signedChartFrozen b k g q x y e₁ e₂ e₃ (chartPulseParameter (zZero g x y)) := by
  let ι := SignedTailSample b b (k+b)
  let T := (4:ℝ)^b
  let W := w (zZero g x y)/S g x y
  let p := chartPulseParameter (zZero g x y)
  let A (v : ℝ × ℝ) := signedResidualPulse e₁ p v.1*signedResidualPulse e₃ p v.2
  let Y (t : ι) := firstVariation g x y (signedTailX t) (signedTailY t)
  let B (t : ι) (v : ℝ × ℝ) := signedResidualPulse e₂ p (middle g q x y v-T*Y t)
  let wt := signedTailWeight b b (k+b)
  let P (t : ι) (v : ℝ × ℝ) := A v*B t v
  let G (v : ℝ × ℝ) := A v*(T*∑ t : ι, wt*B t v)
  have hT : 0 < T := by dsimp [T]; positivity
  have hW (t : ι) (v : ℝ × ℝ) :
      signedChartFrozenTest g q d x y (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v = W*P t v := by
    unfold signedChartFrozenTest chartPulseProduct frozenMiddle
    rw [hdq]
    dsimp only [W,P,A,B,T,Y,p]
    ring
  have hA : Measurable A := ((residualPulse_measurable e₁ p).comp measurable_fst).mul
    ((residualPulse_measurable e₃ p).comp measurable_snd)
  have hB (t : ι) : Measurable (B t) := by
    change Measurable (fun v => signedResidualPulse e₂ p (middle g q x y v-T*Y t))
    apply (residualPulse_measurable e₂ p).comp
    unfold middle
    fun_prop
  have hP (t : ι) : Integrable (P t) signedUnitSquare := by
    refine Integrable.of_bound (hA.mul (hB t)).aestronglyMeasurable 27 (ae_of_all _ fun v => ?_)
    change ‖A v*B t v‖ ≤ 27
    simp only [Real.norm_eq_abs, A, B, abs_mul]
    exact (mul_le_mul (mul_le_mul (signedResidualPulse_bound e₁ p v.1) (signedResidualPulse_bound e₃ p v.2)
      (abs_nonneg _) (by norm_num)) (signedResidualPulse_bound e₂ p _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hGsum : (fun v => ∑ t : ι, (T*wt)*P t v) = G := by
    funext v
    dsimp only [P,G]
    calc
      _ = ∑ t : ι, (A v*T)*(wt*B t v) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hG : Integrable G signedUnitSquare := by
    rw [← hGsum]
    exact integrable_finsetSum _ fun t _ => (hP t).const_mul (T*wt)
  have hchart : (∫ v, G v ∂signedUnitSquare) = signedChartFrozen b k g q x y e₁ e₂ e₃ p := by
    rw [signedUnitSquare,integral_prod _ hG]
    rfl
  have hsum : (fun v => ∑ t : ι, wt*(W*P t v)) = (fun v => (W/T)*G v) := by
    funext v
    rw [← hGsum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by field_simp [hT.ne']
  calc
    _ = ∑ t : ι, ∫ v, wt*(W*P t v) ∂signedUnitSquare := by
      simp_rw [hW,Fintype.expect_eq_sum_div_card]
      rw [div_eq_mul_inv, ← tailWeight_eq_inv_card, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      simp only [integral_const_mul]
      change (W * (∫ v, P t v ∂signedUnitSquare)) * wt = _
      ring
    _ = ∫ v, ∑ t : ι, wt*(W*P t v) ∂signedUnitSquare :=
      (integral_finsetSum _ fun t _ => ((hP t).const_mul W).const_mul wt).symm
    _ = _ := by
      rw [hsum,integral_const_mul,hchart]

end Favard.TripleGeometry
