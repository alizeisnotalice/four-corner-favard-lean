import Favard.LaggedFourierPhysical
import Favard.CorrelatedPlanarEnergy
import Favard.CorrelatedPlanarArchive
import Favard.FrozenPlancherel

noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
namespace Favard

set_option maxHeartbeats 350000

private theorem memLp_laggedSpaceAmplitude (e : Bool) (h : ℝ) (b : ℕ)
    {z : ℝ} (hz : z ∈ Ioo 0 1) (p : ENNReal) :
    MemLp (laggedSpaceAmplitude e h b z) p := by
  let S := Icc (-1:ℝ) 1
  let F := laggedSpaceAmplitude e h b z
  have hm : Measurable F := by
    cases e
    · exact (Complex.continuous_ofReal.comp ((laggedSuffix_joint_continuous h b).comp
        (continuous_const.prodMk continuous_id : Continuous (fun u : ℝ => (z,u))))).measurable
    · let f (u w : ℝ) : ℝ := laggedSuffixIncrement h b w u
      have hs : Continuous (fun p : ℝ × ℝ => (p.2,p.1)) :=
        continuous_snd.prodMk continuous_fst
      have hsw := (laggedSuffix_joint_continuous h b).comp hs
      have hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
        simpa only [Function.comp_def,f] using hsw
      have hM : Measurable (fun p : ℝ × ℝ => deriv (f p.1) p.2) :=
        measurable_deriv_with_param (show Continuous f.uncurry from hc)
      have hmap : Measurable (fun u : ℝ => (u,z)) := measurable_id.prodMk measurable_const
      have hD := hM.comp hmap
      exact Complex.continuous_ofReal.measurable.comp hD
  have hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ‖F u‖ ≤ C := by
    cases e
    · let G (u : ℝ) : ℂ := laggedSuffixIncrement h b z u
      have hmap : Continuous (fun u : ℝ => (z,u)) := continuous_const.prodMk continuous_id
      have hc := (laggedSuffix_joint_continuous h b).comp hmap
      have hg : Continuous G := Complex.continuous_ofReal.comp hc
      have hS : IsCompact S := isCompact_Icc
      obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
      exact ⟨max 0 C,le_max_left _ _,fun u hu => (hC u hu).trans (le_max_right _ _)⟩
    · obtain ⟨K,hK⟩ := laggedSuffix_param_lip h b
      refine ⟨K,K.coe_nonneg,fun u _ => ?_⟩
      simpa only [F,laggedSpaceAmplitude,if_true,Complex.norm_real] using
        norm_deriv_le_of_lipschitz (x₀ := z) (hK u)
  obtain ⟨C,hC,hB⟩ := hB
  letI : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  have hM : MemLp (S.indicator (fun _ : ℝ => C)) p :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (memLp_const C)
  apply hM.mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun u => ?_
  by_cases hu : u ∈ S
  · simpa [hu,abs_of_nonneg hC] using hB u hu
  · have hn := norm_laggedSpaceAmplitude_sq e h b z u
    rw [laggedSpaceEnergy_off e h b hz hu] at hn
    change ‖F u‖^2 = 0 at hn
    have he : ‖F u‖ = 0 := sq_eq_zero_iff.mp hn
    simp [hu,he]

theorem laggedSpaceEnergy_integral_eq (e : Bool) (h : ℝ) (b : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (∫ u, laggedSpaceEnergy e h b u z) =
      ∫ s, CorrelatedPlanar.frequencyEnergy e (laggedConstantLaw h) b z s := by
  have hi := memLp_laggedSpaceAmplitude e h b hz 1
  have hp := memLp_laggedSpaceAmplitude e h b hz 2
  have hF := classicalFourier_energy (memLp_one_iff_integrable.mp hi) hp
  simp only [norm_laggedSpaceAmplitude_sq] at hF
  simp_rw [fourier_laggedSpaceAmplitude e h b hz] at hF
  have he (s : ℝ) :
      ‖if e then CorrelatedPlanar.projectedGrad (laggedConstantLaw h) b z (-s)
       else CorrelatedPlanar.projectedDiff (laggedConstantLaw h) b z (-s)‖^2 =
      CorrelatedPlanar.frequencyEnergy e (laggedConstantLaw h) b z (-s) := by cases e <;> rfl
  simp_rw [he] at hF
  rw [← hF]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding _

theorem lagged_space_energy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Bool) (h : ℝ) (b : ℕ) {c d : ℝ}, 0 < c → c ≤ d → d < 1 →
      (∫ z in Icc c d, ∫ u, laggedSpaceEnergy e h b u z) ≤
        C*((4:ℝ)^b)^(if e then 3 else 1)*CorrelatedPlanar.collision (laggedConstantLaw h) b := by
  obtain ⟨C,hC,hBound⟩ := CorrelatedPlanar.frequencyEnergy_bound
  refine ⟨C,hC,?_⟩
  intro e h b c d hc hcd hd
  have hE : (∫ z in Icc c d, ∫ u, laggedSpaceEnergy e h b u z) =
      ∫ z in Icc c d, ∫ s, CorrelatedPlanar.frequencyEnergy e (laggedConstantLaw h) b z s := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    exact laggedSpaceEnergy_integral_eq e h b ⟨hc.trans_le hz.1,hz.2.trans_lt hd⟩
  rw [hE]
  let v : ℝ := ∑ u : CorrelatedPlanar.Digit, (laggedTiltProb h u.1 u.2)^2
  have hv : (1/9:ℝ) ≤ v :=
    CorrelatedPlanar.one_ninth_le_single_collision ((laggedConstantLaw_probability h).2 0)
  have hV (j : ℕ) : CorrelatedPlanar.collision (laggedConstantLaw h) j = v^j :=
    CorrelatedPlanar.laggedLaw_collision h j
  have h := hBound (laggedConstantLaw_probability h) hv hV hc.le hcd hd.le e b
  rw [← hV] at h
  cases e <;> exact h

end Favard
#print axioms Favard.lagged_space_energy_bound
