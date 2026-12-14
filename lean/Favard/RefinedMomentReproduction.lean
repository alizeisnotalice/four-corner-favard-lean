import Favard.RefinedMomentAngular
import Mathlib.MeasureTheory.Integral.Prod

/-! The weighted spatial square envelope supplied by an angular reproducing kernel. -/
noncomputable section
open MeasureTheory Set
namespace Favard

private theorem refined_weighted_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P H : α → ℝ} (hP : ∀ w, 0 ≤ P w) (hH : AEMeasurable H μ)
    (hI : Integrable P μ) (hJ : Integrable (fun w => P w*(H w)^2) μ) :
    Integrable (fun w => P w*|H w|) μ ∧
      (∫ w, P w*|H w| ∂μ) ≤ √(∫ w, P w ∂μ)*√(∫ w, P w*(H w)^2 ∂μ) := by
  let f (w) := √(P w)
  let g (w) := √(P w)*|H w|
  have hf₀ (w) : 0 ≤ f w := Real.sqrt_nonneg _
  have hg₀ (w) : 0 ≤ g w := mul_nonneg (hf₀ w) (abs_nonneg _)
  have he₀ (w) : f w^2 = P w := Real.sq_sqrt (hP w)
  have he₁ (w) : g w^2 = P w*(H w)^2 := by dsimp [g]; rw [mul_pow,Real.sq_sqrt (hP w),sq_abs]
  have he₂ (w) : f w*g w=P w*|H w| := by
    change √(P w)*(√(P w)*|H w|)=_
    rw [← mul_assoc,Real.mul_self_sqrt (hP w)]
  have hfM : AEMeasurable f μ := Real.continuous_sqrt.measurable.comp_aemeasurable hI.aemeasurable
  have hAbsM : AEMeasurable (fun w => |H w|) μ := continuous_abs.measurable.comp_aemeasurable hH
  have hgM : AEMeasurable g μ := hfM.mul hAbsM
  have hf : MemLp f (ENNReal.ofReal 2) μ := by
    apply (integrable_norm_rpow_iff hfM.aestronglyMeasurable (by norm_num) (by simp)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2), Real.rpow_ofNat, Real.norm_of_nonneg (hf₀ _),he₀] using hI
  have hg : MemLp g (ENNReal.ofReal 2) μ := by
    apply (integrable_norm_rpow_iff hgM.aestronglyMeasurable (by norm_num) (by simp)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2), Real.rpow_ofNat, Real.norm_of_nonneg (hg₀ _),he₁] using hJ
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hg₀) hf hg
  refine ⟨(hI.add hJ).mono' (hI.aemeasurable.mul hAbsM).aestronglyMeasurable ?_,?_⟩
  · refine Filter.Eventually.of_forall fun w => ?_
    change ‖P w*|H w|‖ ≤ P w+P w*(H w)^2
    rw [Real.norm_of_nonneg (mul_nonneg (hP w) (abs_nonneg _)),← mul_one_add]
    apply mul_le_mul_of_nonneg_left _ (hP w)
    nlinarith [sq_nonneg (|H w|-(1/2)),sq_abs (H w)]
  · simpa only [he₂,Real.rpow_ofNat,he₀,he₁,← Real.sqrt_eq_rpow] using hc

/-- A reproducing kernel bounded by a common integrable weight gives a spatial
square envelope simultaneously for all angular parameters in the bin. -/
theorem refined_reproduction_majorant {I : Set ℝ} {P : ℝ → ℝ} {H K : ℝ → ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hP : ∀ w, 0 ≤ P w) (hI : Integrable P)
    (hMass : (∫ w, P w) ≤ M) (hH : ∀ x, AEMeasurable (fun w => H w x) volume)
    (hJ : ∀ x, Integrable (fun w => P w*(H w x)^2))
    (hJoint : Integrable (fun p : ℝ × ℝ => P p.2*(H p.2 p.1)^2) ((volume : Measure ℝ).prod volume))
    (hK : ∀ z ∈ I, ∀ w, |K z w| ≤ P w)
    (hRep : ∀ z ∈ I, ∀ x, H z x = ∫ w, K z w*H w x) :
    let G := fun x => M*∫ w, P w*(H w x)^2
    Integrable G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ z ∈ I, ∀ x, (H z x)^2 ≤ G x) ∧
      (∫ x, G x) = M*∫ w, P w * (∫ x, (H w x)^2) := by
  let G := fun x => M*∫ w, P w*(H w x)^2
  have hJ₀ (x) : 0 ≤ ∫ w, P w*(H w x)^2 := integral_nonneg fun w => mul_nonneg (hP w) (sq_nonneg _)
  refine ⟨hJoint.integral_prod_left.const_mul M,fun x => mul_nonneg hM (hJ₀ x),?_,?_⟩
  · intro z hz x
    obtain ⟨hAbs,hCS⟩ := refined_weighted_cauchy hP (hH x) hI (hJ x)
    have hbound : |H z x| ≤ √M * √(∫ w, P w*(H w x)^2) := by
      rw [hRep z hz x]
      calc
        _ ≤ ∫ w, |K z w*H w x| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w : ℝ => K z w*H w x)
        _ ≤ ∫ w, P w*|H w x| := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun w => abs_nonneg _) hAbs
          (Filter.Eventually.of_forall fun w => by
            change |K z w*H w x| ≤ P w*|H w x|
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hK z hz w) (abs_nonneg _))
        _ ≤ _ := hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMass) (Real.sqrt_nonneg _))
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hM,Real.sq_sqrt (hJ₀ x)] at hSq
    exact hSq
  · change (∫ x, M*∫ w, P w*(H w x)^2) = _
    rw [integral_const_mul]
    congr 1
    calc
      _ = ∫ p : ℝ × ℝ, P p.2*(H p.2 p.1)^2 ∂((volume : Measure ℝ).prod volume) := (integral_prod _ hJoint).symm
      _ = ∫ w, ∫ x, P w*(H w x)^2 := integral_prod_symm _ hJoint
      _ = _ := by simp_rw [integral_const_mul]

end Favard
