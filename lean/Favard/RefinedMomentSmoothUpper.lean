import Favard.RefinedMomentSmoothCompare
import Favard.RefinedMomentActive

/-! Angular masses of shrinking intervals in the exact projected difference law. -/
noncomputable section
open MeasureTheory Set Finset
open scoped BoundedContinuousFunction
namespace Favard

private def cutOne : ℝ → ℝ := (Set.Ioo (-1) 1).indicator (fun _ => 1)

private theorem cutOne_measurable : Measurable cutOne := measurable_const.indicator measurableSet_Ioo

private theorem cutOne_norm (x : ℝ) : ‖cutOne x‖ ≤ 1 := by
  unfold cutOne
  by_cases h : x ∈ Set.Ioo (-1:ℝ) 1 <;> simp [h]

def refinedBall (j : ℕ) (c : ℝ) : Set (ℝ × ℝ) :=
  {p | |(4:ℝ)^j*(c+p.1-p.2)| < 1}

private theorem measurableSet_refinedBall (j : ℕ) (c : ℝ) : MeasurableSet (refinedBall j c) :=
  measurableSet_lt (f := fun p : ℝ × ℝ => |(4:ℝ)^j*(c+p.1-p.2)|)
    (by fun_prop) measurable_const

private theorem cutOne_eq_indicator (j : ℕ) (c : ℝ) (p : ℝ × ℝ) :
    cutOne ((4:ℝ)^j*(c+p.1-p.2)) = (refinedBall j c).indicator (fun _ => (1:ℝ)) p := by
  have h : (4:ℝ)^j*(c+p.1-p.2) ∈ Set.Ioo (-1:ℝ) 1 ↔ p ∈ refinedBall j c := by
    simp only [refinedBall,mem_ofPred_eq,abs_lt,Set.mem_Ioo]
  by_cases hp : p ∈ refinedBall j c
  · simp [cutOne,h.mpr hp,hp]
  · have hp' : (4:ℝ)^j*(c+p.1-p.2) ∉ Set.Ioo (-1:ℝ) 1 := fun hm => hp (h.mp hm)
    simp [cutOne,hp',hp]

private theorem cut_mass (j : ℕ) (t c : ℝ) :
    refinedMeasurableProfile cutOne j t c =
      (4:ℝ)^j*((projectionLaw t).prod (projectionLaw t)).real (refinedBall j c) := by
  change (∫ p : ℝ × ℝ, (4:ℝ)^j * cutOne ((4:ℝ)^j*(c+p.1-p.2)) ∂(projectionLaw t).prod (projectionLaw t)) = _
  simp_rw [cutOne_eq_indicator]
  rw [integral_const_mul,integral_indicator_const 1 (measurableSet_refinedBall j c),smul_eq_mul,mul_one]

private theorem cutOne_base_le_wide {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    refinedMeasurableProfile cutOne 0 t c ≤ refinedWideState c := by
  let μ := (projectionLaw t).prod (projectionLaw t)
  rw [cut_mass,pow_zero,one_mul]
  change μ.real (refinedBall 0 c) ≤ _
  by_cases hc : |c| ≤ 2
  · rw [show refinedWideState c = 1 from ite_eq_left hc,← probReal_univ (μ:=μ)]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  · rw [show refinedWideState c = 0 from ite_eq_right hc]
    have h := projectionLaw_ae_unit ht
    have hp : ∀ᵐ p ∂μ, p ∉ refinedBall 0 c := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
        Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
      intro hb
      have hsmall : |c+p.1-p.2| < 1 := by simpa [refinedBall] using hb
      have hdiff : |p.1-p.2| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩
      have he : |c| ≤ |c+p.1-p.2|+|p.1-p.2| := by
        rw [add_sub_assoc]
        simpa only [add_sub_cancel_right] using abs_sub (c+(p.1-p.2)) (p.1-p.2)
      exact hc (by linarith only [he,hsmall,hdiff])
    rw [measureReal_def,measure_eq_zero_iff_ae_notMem.mpr hp,ENNReal.toReal_zero]

/-- The radius-4⁻ʲ mass of the true difference law is controlled by the triangular
approximation on every compact interior slope interval. -/
theorem refined_pairBall_le {t c η ε : ℝ} (ht : 0 ≤ t)
    (hη : 0 < η) (hl : 1+η ≤ normShift t) (hu : normShift t ≤ 3/2)
    (hε : 0 < ε) (hc : |c| ≤ 1-ε) (j : ℕ) :
    (4:ℝ)^j*((projectionLaw t).prod (projectionLaw t)).real (refinedBall j c) ≤
      (384/η+1/ε)*autocorrelation j t c := by
  rw [← cut_mass,refinedMeasurableProfile_eq_iterate cutOne_measurable cutOne_norm j ht,
    autocorrelation_eq_transfer]
  have h := (transfer_monotone (normShift t)).iterate j (cutOne_base_le_wide ht) c
  have hw := refined_wide_active_le_tent hη hl hu hε hc j
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.trans hw) (by positivity)

private def shellWeight (j : ℕ) (y : ℝ) : ℝ :=
  (∑ l ∈ range (j+1), (64*(1/64:ℝ)^l)* (if |y| < (4:ℝ)^l then 1 else 0)) + (1/64:ℝ)^j

private theorem shellWeight_ge_tail (j : ℕ) (y : ℝ) : (1/64:ℝ)^j ≤ shellWeight j y := by
  unfold shellWeight
  apply le_add_of_nonneg_left
  exact sum_nonneg fun i _ => mul_nonneg (by positivity) (by split <;> norm_num)

private theorem shellWeight_envelope {ψ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ y, |ψ y| ≤ C) (hdec : ∀ y, 1 ≤ |y| → |ψ y| ≤ C/|y|^3)
    (j : ℕ) (y : ℝ) : ψ y ≤ C*shellWeight j y := by
  induction j with
  | zero =>
    exact ((le_abs_self _).trans (hB _)).trans (by
      simpa using mul_le_mul_of_nonneg_left (shellWeight_ge_tail 0 y) hC)
  | succ j ih =>
    by_cases hy : |y| < (4:ℝ)^(j+1)
    · apply ih.trans
      apply mul_le_mul_of_nonneg_left _ hC
      simp only [shellWeight,sum_range_succ _ (j+1),ite_eq_left hy,mul_one]
      rw [show 64*(1/64:ℝ)^(j+1)=(1/64:ℝ)^j by rw [pow_succ]; ring]
      exact le_add_of_nonneg_right (by positivity)
    · have h₄ := le_of_not_gt hy
      have h₁ : 1 ≤ |y| := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)).trans h₄
      have hpow : ((4:ℝ)^(j+1))^3 ≤ |y|^3 := pow_le_pow_left₀ (by positivity) h₄ 3
      calc
        _ ≤ C/|y|^3 := (le_abs_self _).trans (hdec y h₁)
        _ ≤ C/((4:ℝ)^(j+1))^3 :=
          div_le_div_of_nonneg_left hC (by positivity) hpow
        _ = C*(1/64:ℝ)^(j+1) := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, div_eq_mul_inv, ← inv_pow]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (shellWeight_ge_tail (j+1) y) hC

private theorem autocorrelation_depth_growth (i l : ℕ) {t : ℝ} (ht : 1/2 ≤ t)
    (hu : t ≤ 1) (c : ℝ) :
    (1/3:ℝ)^l * autocorrelation i t c ≤ autocorrelation (i+l) t c := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (autocorrelation_step_compare (i+l) ht hu c).1

/-- The upper half of the smooth-to-triangle comparison, with a third-order spatial
tail and explicit compactness and growth constants. -/
theorem refinedSmoothProfile_upper (ψ : ℝ →ᵇ ℝ) (j : ℕ) {t c η ε C : ℝ}
    (ht : 1/2 ≤ t) (hu : t ≤ 1)
    (hη : 0 < η) (hl : 1+η ≤ normShift t) (hu' : normShift t ≤ 3/2)
    (hε : 0 < ε) (hc : |c| ≤ 1-ε) (hC : 0 ≤ C)
    (hB : ∀ y, |ψ y| ≤ C) (hdec : ∀ y, 1 ≤ |y| → |ψ y| ≤ C/|y|^3) :
    refinedSmoothProfile ψ j t c ≤
      C*(64*(384/η+1/ε)/(1-(3/16:ℝ))+1/ε)*autocorrelation j t c := by
  let μ := (projectionLaw t).prod (projectionLaw t)
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let S := (4:ℝ)^j
  let Y := fun p : ℝ × ℝ => S*(c+p.1-p.2)
  let B (l : ℕ) := {p | |Y p| < (4:ℝ)^l}
  let A := 384/η+1/ε
  let F := autocorrelation j t c
  let f := fun p : ℝ × ℝ => ∑ l ∈ range (j+1), (64*(1/64:ℝ)^l)*(B l).indicator (fun _ => (1:ℝ)) p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hm (l) : MeasurableSet (B l) := measurableSet_lt (by dsimp [Y]; fun_prop) measurable_const
  have hi (l) : Integrable ((B l).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator (hm _)
  have hI : Integrable f μ :=
    integrable_finsetSum _ (fun l _ => (hi l).const_mul _)
  have hΨ : Integrable (fun p => ψ (Y p)) μ :=
    Integrable.of_bound ((ψ.continuous.comp (by dsimp [Y]; fun_prop)).aestronglyMeasurable)
      C (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hB (Y p))
  have hFn : 0 ≤ F :=
    integral_nonneg fun p => mul_nonneg (Z_nonneg j t p) (Z_nonneg j t (p+c))
  have hBbound (l : ℕ) (h : l ≤ j) : S*μ.real (B l) ≤ A*(12:ℝ)^l*F := by
    have he : B l = refinedBall (j-l) c := by
      ext p
      have hs : S=(4:ℝ)^l*(4:ℝ)^(j-l) := by dsimp [S]; rw [← pow_add,Nat.add_sub_of_le h]
      simp only [B,refinedBall,mem_ofPred_eq,Y,hs,mul_assoc,abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^l)]
      constructor
      · intro h'
        exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (4:ℝ)^l)).mp (by simpa using h')
      · intro h'
        simpa using mul_lt_mul_of_pos_left h' (by positivity : 0 < (4:ℝ)^l)
    have h₁ := refined_pairBall_le (by linarith : 0 ≤ t) hη hl hu' hε hc (j-l)
    have h₂ := autocorrelation_depth_growth (j-l) l ht hu c
    rw [Nat.sub_add_cancel h] at h₂
    rw [he]
    have hs : S=(4:ℝ)^l*(4:ℝ)^(j-l) := by dsimp [S]; rw [← pow_add,Nat.add_sub_of_le h]
    rw [hs,mul_assoc]
    calc
      _ ≤ (4:ℝ)^l*(A*autocorrelation (j-l) t c) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = A*(12:ℝ)^l*((1/3:ℝ)^l*autocorrelation (j-l) t c) := by
        have he : (12:ℝ)^l*(1/3:ℝ)^l = (4:ℝ)^l := by rw [← mul_pow]; norm_num
        rw [mul_assoc A,← mul_assoc ((12:ℝ)^l),he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hfar : S*(1/64:ℝ)^j ≤ (1/ε)*F := by
    have h := autocorrelation_depth_growth 0 j ht hu c
    rw [Nat.zero_add,autocorrelation_zero] at h
    have htc : ε ≤ tent c := (show ε ≤ 1-|c| by linarith).trans (le_max_left _ _)
    have hlower := (mul_le_mul_of_nonneg_left htc (by positivity : 0 ≤ (1/3:ℝ)^j)).trans h
    have he : S*(1/64:ℝ)^j ≤ (1/3:ℝ)^j := by
      dsimp [S]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hh : (1/3:ℝ)^j ≤ F/ε := (le_div_iff₀ hε).mpr hlower
    exact he.trans (hh.trans_eq (by ring))
  have hsum : (∑ l ∈ range (j+1), (3/16:ℝ)^l) ≤ 1/(1-(3/16:ℝ)) := by
    have hs := summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/16:ℝ)) (by norm_num : (3/16:ℝ)<1)
    rw [one_div,← tsum_geometric_of_lt_one (by norm_num : 0 ≤ (3/16:ℝ)) (by norm_num : (3/16:ℝ)<1)]
    exact hs.sum_le_tsum _ (fun _ _ => by positivity)
  have hft : (∫ p, ψ (Y p) ∂μ) ≤ C*((∫ p, f p ∂μ)+(1/64:ℝ)^j) := by
    have hh : Integrable (fun p => C*(f p+(1/64:ℝ)^j)) μ := (hI.add (integrable_const _)).const_mul _
    have hh' := integral_mono_ae hΨ hh (Filter.Eventually.of_forall fun p => by
      simpa only [shellWeight,f,B,indicator,mem_ofPred_eq] using shellWeight_envelope hC hB hdec j (Y p))
    change _ ≤ ∫ p, C*(f p+(1/64:ℝ)^j) ∂μ at hh'
    rw [integral_const_mul,integral_add hI (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul] at hh'
    exact hh'
  have hfBound : S*(∫ p, f p ∂μ) ≤ (64*A/(1-(3/16:ℝ)))*F := by
    change S*(∫ p, ∑ l ∈ range (j+1), (64*(1/64:ℝ)^l)*(B l).indicator (fun _ => (1:ℝ)) p ∂μ) ≤ _
    rw [integral_finsetSum _ (fun l _ => (hi l).const_mul _)]
    simp_rw [integral_const_mul,integral_indicator_const (1:ℝ) (hm _),smul_eq_mul,mul_one]
    rw [mul_sum]
    calc
      _ ≤ ∑ l ∈ range (j+1), (64*(1/64:ℝ)^l)*(A*(12:ℝ)^l*F) := sum_le_sum fun l hl' => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hBbound l (Nat.le_of_lt_succ (mem_range.mp hl'))) (by positivity)
      _ = (64*A*F)*∑ l ∈ range (j+1), (3/16:ℝ)^l := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l _
        rw [show (3/16:ℝ)=1/64*12 by norm_num,mul_pow]
        ring
      _ ≤ (64*A*F)*(1/(1-(3/16:ℝ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  change (∫ p, S*ψ (Y p) ∂μ) ≤ C*(64*A/(1-(3/16:ℝ))+1/ε)*F
  rw [integral_const_mul]
  calc
    _ ≤ S*(C*((∫ p, f p ∂μ)+(1/64:ℝ)^j)) := mul_le_mul_of_nonneg_left hft hS
    _ = C*(S*(∫ p, f p ∂μ)+S*(1/64:ℝ)^j) := by ring
    _ ≤ C*((64*A/(1-(3/16:ℝ)))*F+(1/ε)*F) := mul_le_mul_of_nonneg_left (add_le_add hfBound hfar) hC
    _ = _ := by ring

/-- Two-sided comparison on every closed slope range a positive distance from
the tiling slope. The smooth profile need only satisfy a third-order spatial tail. -/
theorem refinedSmoothRate_comparable (ψ : ℝ →ᵇ ℝ) {η c₀ C : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (hψ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, |x| ≤ 2 → c₀ ≤ ψ x)
    (hB : ∀ y, |ψ y| ≤ C) (hdec : ∀ y, 1 ≤ |y| → |ψ y| ≤ C/|y|^3) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ {t : ℝ}, 1/2 ≤ t → t ≤ 1 → 1+η ≤ normShift t → ∀ j,
      energyIncrement j t ≤ U*refinedSmoothRate ψ j t ∧
      refinedSmoothRate ψ j t ≤ U*energyIncrement j t := by
  let A := C*(64*(384/η+1/(2*η))/(1-(3/16:ℝ))+1/(2*η))
  refine ⟨max 1 (max c₀⁻¹ A), le_max_left _ _, ?_⟩
  intro t ht hu hgap j
  let U := max 1 (max c₀⁻¹ A)
  have hden : 0 < 1+t := by linarith
  have hu' : normShift t ≤ 3/2 := (div_le_iff₀ hden).mpr (by linarith)
  have hε : 0 < 2*η := by positivity
  have harg : |3-2*normShift t| ≤ 1-2*η := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 3-2*normShift t)]
    linarith
  have hL := refinedSmoothRate_lower ψ hc₀.le hψ hψ₁ j ht hu
  have hHi : refinedSmoothRate ψ j t ≤ A*energyIncrement j t := by
    rw [refinedSmoothRate, energyIncrement_eq_autocorrelation j ht hu,
      show 3-normShift t-normShift t=3-2*normShift t by ring]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      ((refinedSmoothProfile_upper ψ j ht hu hη hgap hu' hε harg hC hB hdec).trans_eq (by dsimp [A]; ring))
  have hpos : 1/2 < t := by
    have hh : (1+η)*(1+t) ≤ 3*t := (le_div_iff₀ hden).mp hgap
    nlinarith only [hh, mul_pos hη hden]
  have h₀ : 0 ≤ energyIncrement j t := (energyIncrement_pos j hpos hu).le
  have hd := (mul_nonneg hc₀.le h₀).trans hL
  change _ ≤ U*refinedSmoothRate ψ j t ∧ _ ≤ U*energyIncrement j t
  constructor
  · have h := mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hc₀.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne',one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hd)
  · exact hHi.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h₀)

end Favard
