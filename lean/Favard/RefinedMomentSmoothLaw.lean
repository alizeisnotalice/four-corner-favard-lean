import Favard.ProjectionLaw
import Favard.Transfer
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Smoothing the exact infinite projected difference law. -/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BoundedContinuousFunction
namespace Favard

private def smoothProfileIntegrand (ψ : ℝ → ℝ) (j : ℕ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (4:ℝ)^j * ψ ((4:ℝ)^j*(c+p.1-p.2))

/-- Dilated profiles against the exact projected difference law, including bounded
measurable profiles used to count angular prefixes. -/
def refinedMeasurableProfile (ψ : ℝ → ℝ) (j : ℕ) (t c : ℝ) : ℝ :=
  ∫ p, smoothProfileIntegrand ψ j c p ∂(projectionLaw t).prod (projectionLaw t)

/-- Convolution of the normalized projected difference law with the dilated profile. -/
def refinedSmoothProfile (ψ : ℝ →ᵇ ℝ) (j : ℕ) (t c : ℝ) : ℝ :=
  refinedMeasurableProfile ψ j t c

/-- The smooth rate uses the same evaluation point and factor as the original triangular rate. -/
def refinedSmoothRate (ψ : ℝ →ᵇ ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  refinedSmoothProfile ψ j t (3-2*normShift t)/4

private theorem smoothProfileIntegrand_measurable {ψ : ℝ → ℝ} (hψ : Measurable ψ) (j : ℕ) (c : ℝ) :
    Measurable (smoothProfileIntegrand ψ j c) := by
  unfold smoothProfileIntegrand
  exact measurable_const.mul (hψ.comp (by fun_prop))

private theorem smoothProfileIntegrand_integrable {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ y, ‖ψ y‖ ≤ M) (j : ℕ) (c : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (smoothProfileIntegrand ψ j c) μ := by
  apply Integrable.of_bound (smoothProfileIntegrand_measurable hψ j c).aestronglyMeasurable ((4:ℝ)^j*M)
  exact Filter.Eventually.of_forall fun p => by
    rw [smoothProfileIntegrand,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (4:ℝ)^j)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

private theorem prefixMap_one (i : Fin 4) (t x : ℝ) :
    prefixMap 1 i t x = (x+transferDigit (normShift t) i)/4 := by
  have hshift : prefixShift i t = transferDigit (normShift t) i := by
    fin_cases i <;> rfl
  simp [prefixMap,prefixStart,hshift]
  ring

private theorem projectionLaw_pair_mixture {t : ℝ} (ht : 0 ≤ t) :
    (projectionLaw t).prod (projectionLaw t) = (16:ℝ≥0∞)⁻¹ •
      ∑ p : Fin 4 × Fin 4, ((projectionLaw t).prod (projectionLaw t)).map
        (Prod.map (prefixMap 1 p.1 t) (prefixMap 1 p.2 t)) := by
  let μ := projectionLaw t
  let ν := fun i : Fin 4 => μ.map (prefixMap 1 i t)
  letI : ∀ i : Fin 4, IsProbabilityMeasure (ν i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_prefixMap 1 i t).aemeasurable).mpr (by infer_instance)
  have hμ : μ = (4:ℝ≥0∞)⁻¹ • Measure.sum ν := by
    rw [Measure.sum_fintype, Fin.sum_univ_eq_sum_range (fun i : ℕ => μ.map (prefixMap 1 i t))]
    simpa only [μ, pow_one] using projectionLaw_prefix_mixture 1 ht
  change μ.prod μ = _
  calc
    _ = ((4:ℝ≥0∞)⁻¹ • Measure.sum ν).prod ((4:ℝ≥0∞)⁻¹ • Measure.sum ν) := by rw [← hμ]
    _ = (16:ℝ≥0∞)⁻¹ • Measure.sum (fun p : Fin 4 × Fin 4 => (ν p.1).prod (ν p.2)) := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_sum]
      rw [show (16:ℝ≥0∞)=4*4 by norm_num, ENNReal.mul_inv] <;> simp
    _ = _ := by
      rw [Measure.sum_fintype]
      simp only [ν, Measure.map_prod_map μ μ (measurable_prefixMap 1 _ t) (measurable_prefixMap 1 _ t)]
      rfl

/-- Exact refinement for every bounded measurable profile. -/
theorem refinedMeasurableProfile_succ {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ y, ‖ψ y‖ ≤ M) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    refinedMeasurableProfile ψ (j+1) t c = (1/4:ℝ) *
      transfer (normShift t) (refinedMeasurableProfile ψ j t) c := by
  let μ := (projectionLaw t).prod (projectionLaw t)
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let A (p : Fin 4 × Fin 4) := Prod.map (prefixMap 1 p.1 t) (prefixMap 1 p.2 t)
  have hA (p) : Measurable (A p) := (measurable_prefixMap 1 _ t).prodMap (measurable_prefixMap 1 _ t)
  letI : ∀ p, IsProbabilityMeasure (μ.map (A p)) := fun p =>
    (Measure.isProbabilityMeasure_map_iff (hA p).aemeasurable).mpr (by infer_instance)
  have hμ : μ = (16:ℝ≥0∞)⁻¹ • ∑ p, μ.map (A p) := projectionLaw_pair_mixture ht
  have hterm (p : Fin 4 × Fin 4) :
      (∫ x, smoothProfileIntegrand ψ (j+1) c x ∂μ.map (A p)) =
        4 * refinedMeasurableProfile ψ j t
          (4*c+transferDigit (normShift t) p.1-transferDigit (normShift t) p.2) := by
    rw [integral_map (hA p).aemeasurable
      ((smoothProfileIntegrand_measurable hψ _ _).aestronglyMeasurable)]
    unfold refinedMeasurableProfile
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [A, smoothProfileIntegrand, Prod.map, prefixMap_one,pow_succ]
      rw [show (4:ℝ)^j*4*(c+(x.1+transferDigit (normShift t) p.1)/4-
        (x.2+transferDigit (normShift t) p.2)/4) =
        (4:ℝ)^j*(4*c+transferDigit (normShift t) p.1-transferDigit (normShift t) p.2+x.1-x.2) by ring]
      ring
  conv_lhs =>
    unfold refinedMeasurableProfile
    change ∫ p, smoothProfileIntegrand ψ (j+1) c p ∂μ
    rw [hμ, integral_smul_measure, integral_finsetSum_measure
      (fun p _ => smoothProfileIntegrand_integrable hψ hM (j+1) c (μ.map (A p)))]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  norm_num [transfer] <;> ring

theorem refinedMeasurableProfile_eq_iterate {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ y, ‖ψ y‖ ≤ M) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    refinedMeasurableProfile ψ j t c = (1/4:ℝ)^j *
      ((transfer (normShift t))^[j] (refinedMeasurableProfile ψ 0 t)) c := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [refinedMeasurableProfile_succ hψ hM j ht, funext ih, transfer_const_mul,
      Function.iterate_succ_apply', pow_succ]
    ring

/-- Exact refinement of the smoothed infinite law for bounded continuous kernels. -/
theorem refinedSmoothProfile_succ (ψ : ℝ →ᵇ ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    refinedSmoothProfile ψ (j+1) t c = (1/4:ℝ) *
      transfer (normShift t) (refinedSmoothProfile ψ j t) c :=
  refinedMeasurableProfile_succ ψ.continuous.measurable ψ.norm_coe_le_norm j ht c

end Favard
