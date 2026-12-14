import Favard.InverseBins
import Favard.RelativeSpatialPartition

/-! Integration of the fixed-prefix negative moments and summation over bins. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard

private theorem pullback_integrable {m : ℕ} (w : DifferenceWord m × DifferenceWord m)
    {M : ℝ → ℝ} (hM : Integrable M) : Integrable fun z => M (relativeArgument w z) := by
  let q := kernelA w.1+kernelB w.2
  have hq : 0 < q := by dsimp [q]; linarith [(kernelA_mem_Icc w.1).1,(kernelB_mem_Icc w.2).1,kernelScale_pos m]
  have he (z : ℝ) : relativeArgument w z = -(q/kernelScale m)*z - -(kernelA w.1/kernelScale m) := by
    dsimp [relativeArgument,q]; ring
  simp_rw [he]
  exact (hM.comp_sub_right _).comp_mul_left' (neg_ne_zero.mpr (div_ne_zero hq.ne' (kernelScale_pos m).ne'))

/-- Integral on a single bin, estimated directly by a spatial inverse moment at its center. -/
theorem inverseBins_integral (m b p : ℕ) (hb : b ≤ m) {I : Set ℝ} (hI : MeasurableSet I) {c ε r : ℝ}
    (hc : c ∈ Icc (1/3:ℝ) (1/2)) (hz : I ⊆ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hcε : |3-6*c| ≤ 1-ε) (hzε : ∀ z ∈ I, |3-6*z| ≤ 1-ε)
    (hr : 0 < r) (hr' : 2*r*(384+1/ε) ≤ 1/2)
    (hd : ∀ z ∈ I, |z-c| ≤ kernelScale m/32) (hd' : ∀ z ∈ I, |z-c| ≤ r*kernelScale m/8)
    (hi : IntegrableOn (fun x => (relativeProfile b c x)⁻¹^p) (Icc (-1+r) (1-r))) :
    (∫ z in I, (triangleKernel m z / triangleKernel (m+b) z)^p) ≤
      (2*Real.exp (384+1/ε)*Real.exp (384+1/r))^p *
        (kernelScale m/4) * ∫ x in Icc (-1+r) (1-r), (relativeProfile b c x)⁻¹^p := by
  classical
  let S := inverseBinsStable m c r
  let K := (2*Real.exp (384+1/ε)*Real.exp (384+1/r))^p
  let D := Icc (-1+r) (1-r)
  let F := D.indicator fun x => (relativeProfile b c x)⁻¹^p
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr hi
  have hF₀ (x) : 0 ≤ F x := by
    apply Set.indicator_nonneg
    intro y hy
    apply pow_nonneg
    exact inv_nonneg.mpr (relativeProfile_pos b hc hr (abs_le.mpr ⟨by linarith [hy.1],hy.2⟩)).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hW : 0 ≤ K*(S.card : ℝ)⁻¹ := mul_nonneg hK (by positivity)
  have hsum (z) (hzI : z ∈ I) (w) (hw : w ∈ S) :
      F (relativeArgument w z) = (relativeProfile b c (relativeArgument w z))⁻¹^p := by
    have hw₁ : |relativeArgument w c| ≤ 1-2*r := (Finset.mem_filter.mp hw).2
    have ht := relativeBinInterior_stays w.1 w.2 (by simpa [relativeTerminal_moving_eq_div,relativeArgument] using hw₁) (hd' z hzI)
    change |relativeTerminal z (3-6*z) w.1 w.2| ≤ 1-r at ht
    rw [relativeTerminal_moving_eq_div] at ht
    change |relativeArgument w z| ≤ 1-r at ht
    exact indicator_of_mem (show relativeArgument w z ∈ D from ⟨by linarith [(abs_le.mp ht).1],(abs_le.mp ht).2⟩) _
  have hpt (z) (hzI : z ∈ I) := inverseBins_point m b p hb hc (hz hzI) hε hcε (hzε z hzI) hr hr' (hd z hzI) (hd' z hzI)
  have hq : IntegrableOn (fun z => (triangleKernel m z / triangleKernel (m+b) z)^p) I := by
    have hc'' : ContinuousOn (fun z => (triangleKernel m z / triangleKernel (m+b) z)^p)
        (Icc (1/3:ℝ) (1/2) ∩ {z | |3-6*z| ≤ 1-ε}) := by
      apply ContinuousOn.pow
      exact (continuous_triangleKernel m).continuousOn.div (continuous_triangleKernel _).continuousOn
        (fun z h => (triangleKernel_pos_of_interior _ h.1 hε h.2).ne')
    have hcp : IsCompact (Icc (1/3:ℝ) (1/2) ∩ {z : ℝ | |3-6*z| ≤ 1-ε}) :=
      isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
    exact (hc''.integrableOn_compact hcp).mono_set fun z hzI => ⟨hz hzI,hzε z hzI⟩
  have hL := setIntegral_mono_on hq (((integrable_finsetSum S fun w _ => pullback_integrable w hF).const_mul
    (K*(S.card : ℝ)⁻¹)).integrableOn) hI (fun z hzI => (hpt z hzI).trans_eq (by
      congr 1; apply sum_congr rfl; intro w hw; exact (hsum z hzI w hw).symm))
  rw [integral_const_mul, integral_finsetSum S (fun w _ => (pullback_integrable w hF).integrableOn)] at hL
  have hR := sum_le_sum (s := S) fun w _ => relativeArgument_integral_le w I hF hF₀
  refine hL.trans ((mul_le_mul_of_nonneg_left hR hW).trans ?_)
  simp only [sum_const,nsmul_eq_mul]
  have hFI : ∫ x, F x = ∫ x in D, (relativeProfile b c x)⁻¹^p := integral_indicator measurableSet_Icc
  rw [hFI]
  by_cases hN : (S.card : ℝ) = 0
  · rw [hN]; simp only [inv_zero,mul_zero,zero_mul]
    have hn := integral_nonneg (μ := volume) hF₀
    rw [hFI] at hn
    exact mul_nonneg (mul_nonneg hK (by have := kernelScale_pos m; positivity)) hn
  · change K*(S.card : ℝ)⁻¹*((S.card : ℝ)*(kernelScale m/4 * _)) ≤ K*(kernelScale m/4)*_
    field_simp [hN]; ring_nf; rfl

end Favard
