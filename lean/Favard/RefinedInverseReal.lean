import Favard.InverseBinsIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Extend the fixed-prefix inverse-bin estimate from integer powers to the
real exponent 17/8 by applying convexity after the established first moment. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard

private theorem refined_inverseJensen {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) (hf : ∀ j ∈ S, 0 ≤ f j) {p : ℝ} (hp : 1 ≤ p) :
    (((S.card:ℝ)⁻¹)*∑ j ∈ S, f j)^p ≤ (S.card:ℝ)⁻¹*∑ j ∈ S, (f j)^p := by
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hw : ∑ _j ∈ S, (S.card:ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul,hn.ne']
  have h := (convexOn_rpow hp).map_sum_le (t := S) (w := fun _ => (S.card:ℝ)⁻¹)
    (p := f) (fun _ _ => inv_nonneg.mpr hn.le) hw (fun j hj => hf j hj)
  simpa only [smul_eq_mul,← Finset.mul_sum] using h

/-- The pointwise inverse comparison with the actual stable prefix family. -/
theorem refined_inverseBin_point (m b : ℕ) {p : ℝ} (hp : 1 ≤ p) (hb : b ≤ m) {c z ε r : ℝ}
    (hc : c ∈ Set.Icc (1/3:ℝ) (1/2)) (hz : z ∈ Set.Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hcε : |3-6*c| ≤ 1-ε) (hzε : |3-6*z| ≤ 1-ε)
    (hr : 0 < r) (hr' : 2*r*(384+1/ε) ≤ 1/2)
    (hd : |z-c| ≤ kernelScale m/32) (hd' : |z-c| ≤ r*kernelScale m/8) :
    (triangleKernel m z / triangleKernel (m+b) z)^p ≤
      (2*Real.exp (384+1/ε)*Real.exp (384+1/r))^p *
        ((inverseBinsStable m c r).card : ℝ)⁻¹ *
          ∑ w ∈ inverseBinsStable m c r, ((relativeProfile b c (relativeArgument w z))⁻¹)^p := by
  classical
  let S := inverseBinsStable m c r
  let F (w : DifferenceWord m × DifferenceWord m) := (relativeProfile b c (relativeArgument w z))⁻¹
  let K := 2*Real.exp (384+1/ε)*Real.exp (384+1/r)
  let D := triangleKernel m z / triangleKernel (m+b) z
  have hD : 0 < D := div_pos (triangleKernel_pos_of_interior _ hz hε hzε)
    (triangleKernel_pos_of_interior _ hz hε hzε)
  have h := inverseBins_point m b 1 hb hc hz hε hcε hzε hr hr' hd hd'
  simp only [pow_one] at h
  change D ≤ K*((S.card:ℝ)⁻¹)*∑ w ∈ S, F w at h
  have hS : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at h
    simp only [Finset.card_empty,Nat.cast_zero,inv_zero,mul_zero,Finset.sum_empty] at h
    exact (not_le_of_gt hD) h
  have hF (w : DifferenceWord m × DifferenceWord m) (hw : w ∈ S) : 0 ≤ F w := by
    have hw₁ : |relativeArgument w c| ≤ 1-2*r := (Finset.mem_filter.mp hw).2
    have hx : |relativeArgument w z| ≤ 1-r := by
      simpa only [relativeTerminal_moving_eq_div,relativeArgument] using
        (relativeBinInterior_stays w.1 w.2
          (by simpa only [relativeTerminal_moving_eq_div,relativeArgument] using hw₁) hd')
    exact inv_nonneg.mpr (relativeProfile_pos b hc hr hx).le
  rw [mul_assoc] at h
  have hpow := Real.rpow_le_rpow hD.le h (zero_le_one.trans hp)
  rw [Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (sum_nonneg hF))] at hpow
  exact (hpow.trans (mul_le_mul_of_nonneg_left (refined_inverseJensen S hS F hF hp) (by positivity))).trans_eq (by ring)

private theorem refined_inversePullback {m : ℕ} (w : DifferenceWord m × DifferenceWord m)
    {F : ℝ → ℝ} (hF : Integrable F) : Integrable fun z => F (relativeArgument w z) := by
  let q := kernelA w.1+kernelB w.2
  have hq : 0 < q := by dsimp [q]; linarith [(kernelA_mem_Icc w.1).1,(kernelB_mem_Icc w.2).1,kernelScale_pos m]
  have he (z : ℝ) : relativeArgument w z = -(q/kernelScale m)*z - -(kernelA w.1/kernelScale m) := by
    dsimp [relativeArgument,q]; ring
  simp_rw [he]
  exact (hF.comp_sub_right _).comp_mul_left' (neg_ne_zero.mpr (div_ne_zero hq.ne' (kernelScale_pos m).ne'))

/-- Spatial inverse integration at a fixed angle controls the entire bin's
actual short inverse moment for any real p ≥ 1. -/
theorem refined_inverseBin_integral (m b : ℕ) {p : ℝ} (hp : 1 ≤ p) (hb : b ≤ m)
    {I : Set ℝ} (hI : MeasurableSet I) {c ε r : ℝ}
    (hc : c ∈ Set.Icc (1/3:ℝ) (1/2)) (hz : I ⊆ Set.Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hcε : |3-6*c| ≤ 1-ε) (hzε : ∀ z ∈ I, |3-6*z| ≤ 1-ε)
    (hr : 0 < r) (hr' : 2*r*(384+1/ε) ≤ 1/2)
    (hd : ∀ z ∈ I, |z-c| ≤ kernelScale m/32) (hd' : ∀ z ∈ I, |z-c| ≤ r*kernelScale m/8)
    (hi : IntegrableOn (fun x => ((relativeProfile b c x)⁻¹)^p) (Set.Icc (-1+r) (1-r))) :
    (∫ z in I, (triangleKernel m z / triangleKernel (m+b) z)^p) ≤
      (2*Real.exp (384+1/ε)*Real.exp (384+1/r))^p *
        (kernelScale m/4) * ∫ x in Set.Icc (-1+r) (1-r), ((relativeProfile b c x)⁻¹)^p := by
  classical
  let S := inverseBinsStable m c r
  let K := (2*Real.exp (384+1/ε)*Real.exp (384+1/r))^p
  let D := Set.Icc (-1+r) (1-r)
  let F := D.indicator fun x => ((relativeProfile b c x)⁻¹)^p
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr hi
  have hF₀ (x) : 0 ≤ F x := by
    apply Set.indicator_nonneg
    intro y hy
    apply Real.rpow_nonneg
    exact inv_nonneg.mpr (relativeProfile_pos b hc hr (abs_le.mpr ⟨by linarith [hy.1],hy.2⟩)).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hW : 0 ≤ K*(S.card : ℝ)⁻¹ := mul_nonneg hK (by positivity)
  have hsum (z) (hzI : z ∈ I) (w) (hw : w ∈ S) :
      F (relativeArgument w z) = ((relativeProfile b c (relativeArgument w z))⁻¹)^p := by
    have hw₁ : |relativeArgument w c| ≤ 1-2*r := (Finset.mem_filter.mp hw).2
    have ht := relativeBinInterior_stays w.1 w.2
      (by simpa only [relativeTerminal_moving_eq_div,relativeArgument] using hw₁) (hd' z hzI)
    change |relativeTerminal z (3-6*z) w.1 w.2| ≤ 1-r at ht
    rw [relativeTerminal_moving_eq_div] at ht
    change |relativeArgument w z| ≤ 1-r at ht
    exact indicator_of_mem (show relativeArgument w z ∈ D from ⟨by linarith [(abs_le.mp ht).1],(abs_le.mp ht).2⟩) _
  have hpt (z) (hzI : z ∈ I) := refined_inverseBin_point m b hp hb hc (hz hzI) hε hcε (hzε z hzI) hr hr' (hd z hzI) (hd' z hzI)
  have hq : IntegrableOn (fun z => (triangleKernel m z / triangleKernel (m+b) z)^p) I := by
    let J := Set.Icc (1/3:ℝ) (1/2) ∩ {z | |3-6*z| ≤ 1-ε}
    have hc' : ContinuousOn (fun z => triangleKernel m z / triangleKernel (m+b) z) J :=
      (continuous_triangleKernel m).continuousOn.div (continuous_triangleKernel _).continuousOn
        (fun z h => (triangleKernel_pos_of_interior _ h.1 hε h.2).ne')
    have hc'' := hc'.rpow_const (fun _ _ => Or.inr (zero_le_one.trans hp))
    have hcp : IsCompact J := isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
    exact (hc''.integrableOn_compact hcp).mono_set fun z hzI => ⟨hz hzI,hzε z hzI⟩
  have hL := setIntegral_mono_on hq (((integrable_finsetSum S fun w _ => refined_inversePullback w hF).const_mul
    (K*(S.card : ℝ)⁻¹)).integrableOn) hI (fun z hzI => (hpt z hzI).trans_eq (by
      congr 1; apply sum_congr rfl; intro w hw; exact (hsum z hzI w hw).symm))
  rw [integral_const_mul, integral_finsetSum S (fun w _ => (refined_inversePullback w hF).integrableOn)] at hL
  have hR := sum_le_sum (s := S) fun w _ => relativeArgument_integral_le w I hF hF₀
  refine hL.trans ((mul_le_mul_of_nonneg_left hR hW).trans ?_)
  simp only [sum_const,nsmul_eq_mul]
  have hFI : ∫ x, F x = ∫ x in D, ((relativeProfile b c x)⁻¹)^p := integral_indicator measurableSet_Icc
  rw [hFI]
  by_cases hN : (S.card : ℝ) = 0
  · rw [hN]; simp only [inv_zero,mul_zero,zero_mul]
    have hn := integral_nonneg (μ := volume) hF₀
    rw [hFI] at hn
    exact mul_nonneg (mul_nonneg hK (by have := kernelScale_pos m; positivity)) hn
  · change K*(S.card : ℝ)⁻¹*((S.card : ℝ)*(kernelScale m/4 * _)) ≤ K*(kernelScale m/4)*_
    field_simp [hN]; ring_nf; rfl

end Favard
#print axioms Favard.refined_inverseBin_point
#print axioms Favard.refined_inverseBin_integral
