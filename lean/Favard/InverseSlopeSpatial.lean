import Favard.InverseBinsGlobal
import Favard.InverseSlope

/-! Spatial inverse second moments imply the weighted slope inverse-moment
hypothesis for all compact exterior intervals in the basic band. -/

noncomputable section
open MeasureTheory Set
namespace Favard

theorem continuous_relativeProfile_space (n : ℕ) (z : ℝ) :
    Continuous (relativeProfile n z) := by
  have he : relativeProfile n z = fun x => kernelScale n *
      ∑ v : DifferenceWord n, ∑ w : DifferenceWord n, tent (relativeTerminal z x v w) :=
    funext (relativeProfile_eq_sum n z)
  rw [he]
  unfold relativeTerminal tent
  fun_prop

theorem exteriorInverseMomentInput_of_spatial {a b : ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hsp : ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n z x)⁻¹^2) ≤ H*exteriorRho^n) :
    ∃ C > 0, exteriorInverseMomentInput a b C := by
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨1, zero_lt_one, ?_⟩
    intro m l v _ _
    simp
  obtain ⟨ha', hab', hb'⟩ := compact_slope_endpoints ha hab hb
  have hz {z : ℝ} (h : z ∈ Icc (a/(1+a)) (b/(1+b))) :
      z ∈ Icc (1/3:ℝ) (1/2) := ⟨ha'.le.trans h.1,h.2.trans hb'⟩
  obtain ⟨C,hC,hker⟩ := inverseBins_global ha' hab' hb' (by norm_num : 0 ≤ exteriorRho) 2 (by
    intro r hr
    obtain ⟨H,hH,hH'⟩ := hsp r hr
    refine ⟨H,hH,fun z hz' n => ⟨?_,hH' z hz' n⟩⟩
    have hc : ContinuousOn (fun x => (relativeProfile n z x)⁻¹^2) (Icc (-1+r) (1-r)) := by
      apply ContinuousOn.pow
      apply (continuous_relativeProfile_space n z).continuousOn.inv₀
      intro x hx
      exact (relativeProfile_pos n (hz hz') hr.1 (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)).ne'
    exact hc.integrableOn_compact isCompact_Icc)
  refine ⟨4*(C+1),by positivity,exteriorInverseMomentInput_of_kernel ha hab hb (by positivity) ?_⟩
  intro m l v hl hv
  apply (hker m l v hl hv).trans
  have hnn : 0 ≤ ∫ z in Icc (a/(1+a)) (b/(1+b)), trianglePrefixRatio m z^v :=
    setIntegral_nonneg measurableSet_Icc fun z h => pow_nonneg (div_nonneg
      (le_max_of_le_left zero_le_one) (triangleKernel_pos_of_interior m (hz h)
        (by linarith : 0 < 6*(a/(1+a))-2) (abs_movingStart_le_of_mem_Icc ⟨h.1,h.2.trans hb'⟩)).le) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hnn

end Favard
