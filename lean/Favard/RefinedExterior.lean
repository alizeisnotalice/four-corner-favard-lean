import Favard.RefinedMomentConclude
import Favard.ExteriorMajorant
import Favard.RefinedWeakLateBudget

/-! Exterior stopping input obtained from comparable smoothed rates. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

theorem exterior_rate_of_refined_tests_at {a b C U σ : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 1 ≤ C) (hU : 1 ≤ U) (hσ : 0 < σ) (hKL : σ^refinedH * refinedRho^(1-refinedH) < 1)
    {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (D : ℕ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2, refinedEarlyTest (volume.restrict (Ioc a b))
      d i k ((k+2)/2) (((k:ℝ)+1)^D) C)
    (hLate : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (k+2)/2 < i →
      refinedLateTestAt (volume.restrict (Ioc a b)) d i k ((k+2)/2) σ C) :
    exteriorRateBound a b := by
  obtain ⟨W,hi,hW⟩ := refined_original_majorant_at ha hab hb hC hU hσ hKL hd hc D hEarly hLate
  refine ⟨2*U^2, by positivity, W,hi,?_⟩
  filter_upwards [hW] with t ht
  refine ⟨ht.1,?_⟩
  intro j k hjk
  exact (ht.2 j k hjk).trans (by
    have h : 2*(j:ℝ)+W t ≤ 2*(1+(j:ℝ)+W t) := by linarith only [ht.1]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg U)])

theorem exterior_rate_of_refined_tests {a b C U : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 1 ≤ C) (hU : 1 ≤ U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (D : ℕ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2, refinedEarlyTest (volume.restrict (Ioc a b))
      d i k ((k+2)/2) (((k:ℝ)+1)^D) C)
    (hLate : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (k+2)/2 < i →
      refinedLateTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) C) :
    exteriorRateBound a b :=
  exterior_rate_of_refined_tests_at ha hab hb hC hU (by norm_num)
    ((le_max_right refinedK1 refinedK2).trans_lt refined_multiplier_mem.2) hd hc D hEarly hLate

theorem exterior_rate_of_refined_weak_late_tests {a b C U : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 1 ≤ C) (hU : 1 ≤ U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (D : ℕ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2, refinedEarlyTest (volume.restrict (Ioc a b))
      d i k ((k+2)/2) (((k:ℝ)+1)^D) C)
    (hLate : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (k+2)/2 < i →
      refinedLateTestAt (volume.restrict (Ioc a b)) d i k ((k+2)/2) (refinedTau^(2/3:ℝ)) C) :
    exteriorRateBound a b :=
  exterior_rate_of_refined_tests_at ha hab hb hC hU (by positivity)
    (by simpa only [show 1-refinedH = (8/11:ℝ) by norm_num] using refined_weak_late_multiplier_mem.2)
    hd hc D hEarly hLate

end Favard
