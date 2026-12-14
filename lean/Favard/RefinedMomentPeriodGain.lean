import Favard.RefinedMomentSpectralStep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Iteration of the verified spectral comparison over one period. -/
noncomputable section
open Finset
namespace Favard

private def unitWeight (x : ℝ) : ℝ := refinedSpectrumWeight (2*Real.pi*x)
private def unitTest (x : ℝ) : ℝ := refinedSpectrumTest (2*Real.pi*x)

private theorem unitWeight_nonneg (x : ℝ) : 0 ≤ unitWeight x := by
  let z := Real.cos ((2*Real.pi*x)/2)
  have hz : z^2 ≤ 1 := by
    have hm := Real.neg_one_le_cos ((2*Real.pi*x)/2)
    have hp := Real.cos_le_one ((2*Real.pi*x)/2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1+z by linarith only [hm])]
  exact (Real.rpow_nonneg (sq_nonneg z) (5/2)).trans (refinedSpectrumPoly_ge _ (sq_nonneg z) hz)

private theorem unitWeight_continuous : Continuous unitWeight := by
  unfold unitWeight refinedSpectrumWeight refinedSpectrumPoly
  fun_prop

private theorem unitTest_continuous : Continuous unitTest := by
  unfold unitTest refinedSpectrumTest
  fun_prop

private theorem unitTest_bounds (x : ℝ) : (1/2:ℝ) ≤ unitTest x ∧ unitTest x ≤ 2 := by
  unfold unitTest refinedSpectrumTest
  constructor <;> linarith [Real.neg_one_le_cos (2*Real.pi*x),Real.cos_le_one (2*Real.pi*x)]

private theorem unitWeight_periodic : Function.Periodic unitWeight 1 := by
  intro x
  have hshape (y : ℝ) :
      unitWeight y = refinedSpectrumPoly ((1+Real.cos (2*Real.pi*y))/2) := by
    unfold unitWeight refinedSpectrumWeight
    rw [show Real.cos (2*Real.pi*y) = 2*(Real.cos ((2*Real.pi*y)/2))^2-1 by
      rw [← Real.cos_two_mul,show 2*((2*Real.pi*y)/2)=2*Real.pi*y by ring]]
    congr 1
    ring
  rw [hshape, hshape, show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,
    Real.cos_periodic]

private def fourthAverage (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ range 4, f ((x+i)/4))/4

private theorem integral_fourthAverage {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, fourthAverage f x) = ∫ x in (0:ℝ)..1, f x := by
  unfold fourthAverage
  have hI (i : ℕ) (_ : i ∈ range 4) :
      IntervalIntegrable (fun x : ℝ => f ((x+i)/4)) MeasureTheory.volume 0 1 :=
    (hf.comp (by fun_prop : Continuous (fun x : ℝ => (x+i)/4))).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum hI]
  have h (i : ℕ) : (∫ x in (0:ℝ)..1, f ((x+i)/4)) = 4*∫ x in ((i:ℝ)/4)..((i+1)/4), f x := by
    simp_rw [show ∀ x : ℝ, (x+i)/4=(1/4)*x+(i:ℝ)/4 from fun x => by ring]
    rw [intervalIntegral.integral_comp_mul_add f (by norm_num : (1/4:ℝ) ≠ 0)]
    norm_num [smul_eq_mul]
    rw [show 1/4+(i:ℝ)/4=(i+1)/4 by ring]
  simp_rw [h]
  rw [← mul_sum, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  simpa using intervalIntegral.sum_integral_adjacent_intervals (f := f)
    (a := fun k : ℕ => ((k:ℝ)/4)) (n := 4) fun k _ => hf.intervalIntegrable _ _

private theorem fourthAverage_gain (x : ℝ) :
    fourthAverage (fun y => unitWeight y * unitTest y) x ≤ (847/2500:ℝ)*unitTest x := by
  have h0 : 2*Real.pi*(x/4) = Real.pi*x/2 := by ring
  have h1 : 2*Real.pi*((x+1)/4) = Real.pi*x/2+Real.pi/2 := by ring
  have h2 : 2*Real.pi*((x+2)/4) = Real.pi*x/2+Real.pi := by ring
  have h3 : 2*Real.pi*((x+3)/4) = Real.pi*x/2+3*Real.pi/2 := by ring
  have h4 : 4*(Real.pi*x/2)=2*Real.pi*x := by ring
  have h := refinedSpectrum_quarter_gain (Real.pi*x/2)
  rw [h4] at h
  simpa only [fourthAverage, sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_add, add_zero, unitWeight, unitTest, h0,h1,h2,h3] using h

private def unitProduct (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ range n, unitWeight ((4:ℝ)^j*x)

private theorem unitProduct_nonneg (n : ℕ) (x : ℝ) : 0 ≤ unitProduct n x :=
  prod_nonneg fun _ _ => unitWeight_nonneg _

private theorem unitProduct_continuous (n : ℕ) : Continuous (unitProduct n) :=
  continuous_finsetProd _ fun _ _ => unitWeight_continuous.comp (continuous_const.mul continuous_id)

private theorem unitProduct_periodic (n : ℕ) : Function.Periodic (unitProduct n) 1 := by
  intro x
  unfold unitProduct
  apply prod_congr rfl
  intro j _
  rw [mul_add, mul_one, show (4:ℝ)^j=(4^j:ℕ) • (1:ℝ) by simp [nsmul_eq_mul]]
  exact unitWeight_periodic.nsmul (4^j) _

private theorem unitProduct_succ (n : ℕ) (x : ℝ) :
    unitProduct (n+1) x = unitWeight x * unitProduct n (4*x) := by
  unfold unitProduct
  rw [prod_range_succ',pow_zero, one_mul,mul_comm]
  refine congr_arg (fun y => unitWeight x * y) (prod_congr rfl (fun j _ => ?_))
  rw [pow_succ,mul_assoc]

private theorem test_step (n : ℕ) :
    (∫ x in (0:ℝ)..1, unitTest x*unitProduct (n+1) x) ≤
    (847/2500:ℝ)*∫ x in (0:ℝ)..1, unitTest x*unitProduct n x := by
  rw [← integral_fourthAverage (f := fun x => unitTest x * unitProduct (n+1) x)
    (unitTest_continuous.mul (unitProduct_continuous _)),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
  · apply Continuous.intervalIntegrable
    unfold fourthAverage
    exact (continuous_finsetSum _ (fun i _ =>
      (unitTest_continuous.mul (unitProduct_continuous _)).comp (by fun_prop))).div_const _
  · exact (continuous_const.mul (unitTest_continuous.mul (unitProduct_continuous _))).intervalIntegrable _ _
  intro x _
  have hper (i : ℕ) : unitProduct n (4*((x+i)/4)) = unitProduct n x := by
    rw [show 4*((x+i)/4)=x+i • (1:ℝ) by simp [nsmul_eq_mul]; ring]
    exact (unitProduct_periodic n).nsmul i x
  unfold fourthAverage
  simp_rw [unitProduct_succ,hper,show ∀ y q : ℝ, unitTest y*(unitWeight y*q) =
    (unitWeight y*unitTest y)*q from fun _ _ => by ring]
  rw [← sum_mul, mul_div_right_comm]
  change (fourthAverage (fun y => unitWeight y * unitTest y) x) * unitProduct n x ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fourthAverage_gain x) (unitProduct_nonneg _ _)

/-- Certified per-period decay of the product of the original Fourier-power
majorants. The constant 4 includes the initial and final positive test weights. -/
theorem refinedSpectrum_product_gain (n : ℕ) :
    (∫ x in (0:ℝ)..1, ∏ j ∈ range n, refinedSpectrumWeight (2*Real.pi*((4:ℝ)^j*x))) ≤
      4*(847/2500:ℝ)^n := by
  have h (n) : (∫ x in (0:ℝ)..1, unitTest x*unitProduct n x) ≤ 2*(847/2500:ℝ)^n := by
    induction n with
    | zero =>
      have he : (∫ x in (0:ℝ)..1, unitTest x) ≤ ∫ _ in (0:ℝ)..1, (2:ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (unitTest_continuous.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun x _ => (unitTest_bounds x).2)
      simpa [unitProduct] using he
    | succ n ih =>
      exact (test_step n).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ]; ring))
  change (∫ x in (0:ℝ)..1, unitProduct n x) ≤ _
  have hle : (∫ x in (0:ℝ)..1, unitProduct n x) ≤
      ∫ x in (0:ℝ)..1, 2*(unitTest x * unitProduct n x) :=
    intervalIntegral.integral_mono_on (by norm_num) ((unitProduct_continuous _).intervalIntegrable _ _)
      ((continuous_const.mul (unitTest_continuous.mul (unitProduct_continuous _))).intervalIntegrable _ _)
      (fun x _ => by
        nlinarith [mul_le_mul_of_nonneg_right (unitTest_bounds x).1 (unitProduct_nonneg n x)])
  rw [intervalIntegral.integral_const_mul] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left (h n) (by norm_num)).trans_eq (by ring))

end Favard
