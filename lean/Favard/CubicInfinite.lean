import Favard.CubicInfiniteFinite
import Favard.ProjectionLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The modulus of the actual projected Cantor law is the limit of the finite products. -/
noncomputable section
open MeasureTheory Set Finset Filter Topology
namespace Favard

/-- Fourier transform of the projected probability measure, with phase `-2πixs`. -/
def projectionLawFourier (t s : ℝ) : ℂ :=
  ∫ x, fourierAtom x s ∂projectionLaw t

private theorem continuous_fourierAtom : Continuous (fourierAtom.uncurry) := by
  unfold fourierAtom phaseRate Function.uncurry
  fun_prop

private theorem continuous_fourierAtom_x (s : ℝ) : Continuous (fun x => fourierAtom x s) := by
  unfold fourierAtom phaseRate
  fun_prop

theorem projectionLawFourier_zero (t : ℝ) : projectionLawFourier t 0 = 1 := by
  simp [projectionLawFourier, fourierAtom]

theorem norm_projectionLawFourier_le_one (t s : ℝ) : ‖projectionLawFourier t s‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_fourierAtom, integral_const, probReal_univ, one_smul]

private theorem projectionLawFourier_stream (t s : ℝ) :
    projectionLawFourier t s = ∫ ω, fourierAtom (projectionValue t ω) s ∂cornerStreamLaw := by
  have hc := continuous_fourierAtom_x s
  exact integral_map (measurable_projectionValue t).aemeasurable hc.aestronglyMeasurable

theorem continuousAt_projectionLawFourier {p : ℝ × ℝ} (hp : p.1 ≠ -1) :
    ContinuousAt projectionLawFourier.uncurry p := by
  change ContinuousAt (fun q : ℝ × ℝ => projectionLawFourier q.1 q.2) p
  simp_rw [projectionLawFourier_stream]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · apply Eventually.of_forall
    intro q
    exact ((continuous_fourierAtom_x q.2).measurable.comp
      (measurable_projectionValue q.1)).aestronglyMeasurable
  · exact Eventually.of_forall fun q => ae_of_all _ fun ω => (norm_fourierAtom _ _).le
  · exact integrable_const _
  · apply ae_of_all
    intro ω
    have hD : 1 + p.1 ≠ 0 := by intro h; apply hp; linarith
    have hV : ContinuousAt (fun q : ℝ × ℝ => projectionValue q.1 ω) p := by
      unfold projectionValue
      fun_prop
    have hh : ContinuousAt (fun q : ℝ × ℝ => (projectionValue q.1 ω, q.2)) p :=
      hV.prodMk continuous_snd.continuousAt
    have hcomp : ContinuousAt (fourierAtom.uncurry ∘
        fun q : ℝ × ℝ => (projectionValue q.1 ω, q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => (projectionValue q.1 ω, q.2))
        continuous_fourierAtom.continuousAt hh
    exact hcomp

private theorem projectionLawFourier_branch {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    projectionLawFourier t s =
      ((1+fourierAtom (normShift t/4) s)/2)*
      ((1+fourierAtom ((3-normShift t)/4) s)/2)*projectionLawFourier t (s/4) := by
  have hc := continuous_fourierAtom_x s
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun x => fourierAtom x s) μ :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_fourierAtom x s).le)
  have hm (i : ℕ) :
      (∫ x, fourierAtom x s ∂(projectionLaw t).map (prefixMap 1 i t)) =
        fourierAtom (prefixShift i t/4) s * projectionLawFourier t (s/4) := by
    rw [integral_map (measurable_prefixMap 1 i t).aemeasurable hc.aestronglyMeasurable]
    have he (x : ℝ) : fourierAtom (prefixMap 1 i t x) s =
        fourierAtom (prefixShift i t/4) s * fourierAtom x (s/4) := by
      rw [show prefixMap 1 i t x = prefixShift i t/4 + x/4 by
        simp [prefixMap, prefixStart]]
      rw [fourierAtom_add, fourierAtom_div_left x]
    simp_rw [he, integral_const_mul, projectionLawFourier]
  unfold projectionLawFourier at *
  nth_rw 1 [projectionLaw_prefix_mixture 1 ht]
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => hi _)]
  simp_rw [hm]
  rw [← sum_mul]
  norm_num [Finset.sum_range_succ, prefixShift, ENNReal.toReal_inv, smul_eq_mul]
  have he : fourierAtom (3/4) s =
      fourierAtom (normShift t/4) s * fourierAtom ((3-normShift t)/4) s := by
    rw [← fourierAtom_add]
    congr 1
    ring
  have hzero : fourierAtom 0 s = 1 := by simp [fourierAtom, phaseRate]
  rw [he, hzero]
  ring

private theorem norm_projectionLawFourier_branch {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ‖projectionLawFourier t s‖ =
      (|Real.cos (3*Real.pi*((1-t/(1+t))*s/4))| *
        |Real.cos (3*Real.pi*((t/(1+t))*s/4))|) * ‖projectionLawFourier t (s/4)‖ := by
  rw [projectionLawFourier_branch ht s, norm_mul, norm_mul,
    norm_fourierAtom_half_sum, norm_fourierAtom_half_sum]
  have h : 1+t ≠ 0 := by positivity
  rw [show Real.pi*(normShift t/4)*s = 3*Real.pi*(t/(1+t)*s/4) by unfold normShift; ring,
    show Real.pi*((3-normShift t)/4)*s = 3*Real.pi*((1-t/(1+t))*s/4) by
      unfold normShift; ring]
  rw [mul_comm |Real.cos (3*Real.pi*(t/(1+t)*s/4))|]

/-- Exact truncation of the modulus, with the original law as the residual factor. -/
theorem norm_projectionLawFourier_prefix {t : ℝ} (ht : 0 ≤ t) (b : ℕ) (s : ℝ) :
    ‖projectionLawFourier t s‖ =
      cubicProjection b (t/(1+t)) s * ‖projectionLawFourier t (s/(4:ℝ)^b)‖ := by
  induction b generalizing s with
  | zero => simp [cubicProjection, cubicCoord]
  | succ b ih =>
    rw [norm_projectionLawFourier_branch ht s, ih (s/4)]
    unfold cubicProjection
    rw [cubicCoord_head, cubicCoord_head,
      show (1-t/(1+t))*(s/4) = ((1-t/(1+t))*s)/4 by ring,
      show t/(1+t)*(s/4) = (t/(1+t)*s)/4 by ring,
      show (s/4)/(4:ℝ)^b = s/(4:ℝ)^(b+1) by rw [pow_succ']; ring]
    ring

/-- Every finite prefix modulus bounds the actual infinite modulus at the same frequency. -/
theorem norm_projectionLawFourier_le_cubicProjection {t : ℝ} (ht : 0 ≤ t) (b : ℕ) (s : ℝ) :
    ‖projectionLawFourier t s‖ ≤ cubicProjection b (t/(1+t)) s := by
  rw [norm_projectionLawFourier_prefix ht b s]
  exact mul_le_of_le_one_right (cubicProjection_nonneg _ _ _) (norm_projectionLawFourier_le_one _ _)

/-- The finite cosine products converge to the modulus of the actual projected law. -/
theorem tendsto_cubicProjection_norm_projectionLawFourier {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    Tendsto (fun b => cubicProjection b (t/(1+t)) s) atTop (𝓝 ‖projectionLawFourier t s‖) := by
  have hs : Tendsto (fun b : ℕ => s/(4:ℝ)^b) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (4:ℝ)⁻¹)
        (by norm_num : (4:ℝ)⁻¹ < 1)).const_mul s
  have hc : Tendsto (fun b : ℕ => (t, s/(4:ℝ)^b)) atTop (𝓝 (t, 0)) := tendsto_const_nhds.prodMk_nhds hs
  have hr : Tendsto (fun b : ℕ => ‖projectionLawFourier t (s/(4:ℝ)^b)‖) atTop (𝓝 1) := by
    have h := (continuousAt_projectionLawFourier (p := (t,0)) (by dsimp; linarith)).norm.tendsto.comp hc
    change Tendsto (fun b : ℕ => ‖projectionLawFourier t (s/(4:ℝ)^b)‖) atTop
      (𝓝 ‖projectionLawFourier t 0‖) at h
    simpa only [projectionLawFourier_zero, norm_one] using h
  have hconst : Tendsto (fun _ : ℕ => ‖projectionLawFourier t s‖) atTop
      (𝓝 ‖projectionLawFourier t s‖) := tendsto_const_nhds
  have hquot := hconst.div hr (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at hquot
  refine hquot.congr' ?_
  have hh : ∀ᶠ b : ℕ in atTop, 0 < ‖projectionLawFourier t (s/(4:ℝ)^b)‖ :=
    hr.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hh] with b hb
  exact (div_eq_iff hb.ne').mpr (norm_projectionLawFourier_prefix ht b s)

end Favard
