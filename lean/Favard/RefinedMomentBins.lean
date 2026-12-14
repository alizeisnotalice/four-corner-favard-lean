import Favard.RefinedMomentTests

/-! Passage from unweighted conditional moments of individual bins to the weighted smooth test. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- A bounded relative oscillation of the nonnegative weight permits the ordinary conditional
moment to be multiplied by that weight before summing over a finite partition. -/
theorem refined_weighted_bin_test {ι : Type*} {s : Finset ι} {μ : Measure ℝ} (ν : ι → Measure ℝ)
    [∀ j, IsFiniteMeasure (ν j)] (partition : μ = ∑ j ∈ s, ν j) {w f : ℝ → ℝ} {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hw : Integrable w μ) (hf : Integrable f μ)
    (hcell : ∀ j ∈ s, ∃ b : ℝ, 0 ≤ b ∧ (∀ᵐ t ∂ν j, 0 ≤ f t ∧ b ≤ w t ∧ w t ≤ U*b) ∧
      (∫ t, f t ∂ν j) ≤ C*(ν j).real univ) :
    refinedTest μ (fun t => w t*f t) ((U*C)*∫ t,w t ∂μ) := by
  subst μ
  have hwi := integrable_finsetSum_measure.mp hw
  have hfi := integrable_finsetSum_measure.mp hf
  have per (j : ι) (hj : j ∈ s) : refinedTest (ν j) (fun t => w t*f t) ((U*C)*∫ t,w t ∂ν j) := by
    obtain ⟨b,hb,ht,hm⟩ := hcell j hj
    have hI : Integrable (fun t => w t * f t) (ν j) := by
      apply ((hfi j hj).const_mul (U*b)).mono' ((hwi j hj).aemeasurable.mul (hfi j hj).aemeasurable).aestronglyMeasurable
      filter_upwards [ht] with t h
      change ‖w t*f t‖ ≤ (U*b)*f t
      rw [Real.norm_of_nonneg (mul_nonneg (hb.trans h.2.1) h.1)]
      exact mul_le_mul_of_nonneg_right h.2.2 h.1
    have he := integral_mono_ae hI ((hfi j hj).const_mul (U*b))
      (ht.mono fun t h => mul_le_mul_of_nonneg_right h.2.2 h.1)
    change _ ≤ ∫ t, (U*b)*f t ∂ν j at he
    rw [integral_const_mul] at he
    have hl := integral_mono_ae (integrable_const b) (hwi j hj) (ht.mono fun _ h => h.2.1)
    rw [integral_const,smul_eq_mul] at hl
    refine ⟨hI,he.trans ((mul_le_mul_of_nonneg_left hm (mul_nonneg hU hb)).trans ?_)⟩
    calc
      _ = U*C*((ν j).real univ*b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (mul_nonneg hU hC)
  refine ⟨integrable_finsetSum_measure.mpr (fun j hj => (per j hj).1),?_⟩
  rw [integral_finsetSum_measure (fun j hj => (per j hj).1),integral_finsetSum_measure hwi,mul_sum]
  exact sum_le_sum fun j hj => (per j hj).2

/-- Dividing by a positive scale throughout a bin costs its lower bound there. -/
theorem refined_bin_normalize {μ : Measure ℝ} [IsFiniteMeasure μ] {u s : ℝ → ℝ} {c B : ℝ}
    (hc : 0 < c) (hu : Integrable u μ) (hs : AEMeasurable s μ)
    (h : ∀ᵐ t ∂μ, 0 ≤ u t ∧ c ≤ s t) (hb : (∫ t,u t ∂μ) ≤ c*B) :
    refinedTest μ (fun t => u t/s t) B := by
  have hn : ∀ᵐ t ∂μ, 0 ≤ u t/s t ∧ u t/s t ≤ u t/c := h.mono fun t ht =>
    ⟨div_nonneg ht.1 (hc.le.trans ht.2),div_le_div_of_nonneg_left ht.1 hc ht.2⟩
  have hi : Integrable (fun t => u t/s t) μ := (hu.div_const _).mono' (hu.aemeasurable.div hs).aestronglyMeasurable
    (hn.mono fun t ht => (Real.norm_of_nonneg ht.1).le.trans ht.2)
  have he := integral_mono_ae hi (hu.div_const c) (hn.mono fun _ ht => ht.2)
  rw [integral_div] at he
  exact ⟨hi,he.trans ((div_le_iff₀ hc).mpr (by simpa [mul_comm] using hb))⟩

end Favard
