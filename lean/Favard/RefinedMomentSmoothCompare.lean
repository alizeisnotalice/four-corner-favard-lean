import Favard.RefinedMomentSmoothLaw
import Favard.RefinedMomentFourier

/-! Lower comparison and the zero-state cancellation for the actual smoothed law. -/
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Favard

private theorem projection_pair_difference_ae {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ p ∂(projectionLaw t).prod (projectionLaw t), |(p : ℝ × ℝ).1-p.2| ≤ 1 := by
  have h := projectionLaw_ae_unit ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
  exact abs_le.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2,hq.1]⟩

/-- If the smoothing profile stays above a positive constant on the two-unit
interval, it dominates the original tent rate at every depth. -/
theorem refinedSmoothProfile_lower (ψ : ℝ →ᵇ ℝ) {c₀ : ℝ}
    (hc : 0 ≤ c₀) (hψ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, |x| ≤ 2 → c₀ ≤ ψ x)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    c₀ * autocorrelation j t x ≤ refinedSmoothProfile ψ j t x := by
  induction j generalizing x with
  | zero =>
    rw [autocorrelation_zero]
    change _ ≤ ∫ p : ℝ × ℝ, (4:ℝ)^0 * ψ ((4:ℝ)^0*(x+p.1-p.2)) ∂(projectionLaw t).prod (projectionLaw t)
    simp only [pow_zero,one_mul]
    have hi : Integrable (fun p : ℝ × ℝ => ψ (x+p.1-p.2)) ((projectionLaw t).prod (projectionLaw t)) := by
      apply Integrable.of_bound (ψ.continuous.comp (by fun_prop)).aestronglyMeasurable ‖ψ‖
      exact Filter.Eventually.of_forall fun p => ψ.norm_coe_le_norm _
    have h := integral_mono_ae (integrable_const (c₀ * tent x)) hi (μ:=(projectionLaw t).prod (projectionLaw t))
      ((projection_pair_difference_ae ht).mono fun p hp => show c₀ * tent x ≤ ψ (x+p.1-p.2) from by
        by_cases hx : |x| ≤ 1
        · have harg : |x+p.1-p.2| ≤ 2 := by
            rw [add_sub_assoc]
            linarith [abs_add_le x (p.1-p.2)]
          exact (mul_le_of_le_one_right hc (max_le (by linarith [abs_nonneg x]) zero_le_one)).trans (hψ₁ _ harg)
        · rw [tent,max_eq_right (by linarith [lt_of_not_ge hx]),mul_zero]
          exact hψ _)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  | succ j ih =>
    rw [autocorrelation_succ, refinedSmoothProfile_succ _ _ ht]
    have hp := transfer_monotone (normShift t) ih x
    rw [transfer_const_mul] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 1/4)]

theorem refinedSmoothRate_lower (ψ : ℝ →ᵇ ℝ) {c₀ : ℝ}
    (hc : 0 ≤ c₀) (hψ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, |x| ≤ 2 → c₀ ≤ ψ x)
    (j : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    c₀ * energyIncrement j t ≤ refinedSmoothRate ψ j t := by
  rw [energyIncrement_eq_autocorrelation j hl hu, refinedSmoothRate,
    show 3-normShift t-normShift t=3-2*normShift t by ring]
  linarith only [refinedSmoothProfile_lower ψ hc hψ hψ₁ j (by linarith : 0 ≤ t) (3-2*normShift t)]

/-- Smoothing an even kernel against the exact difference law preserves evenness. -/
theorem refinedSmoothProfile_even (ψ : ℝ →ᵇ ℝ) (hψ : Function.Even (ψ : ℝ → ℝ))
    (j : ℕ) (t : ℝ) : Function.Even (refinedSmoothProfile ψ j t) := by
  let μ := (projectionLaw t).prod (projectionLaw t)
  intro c
  change (∫ p : ℝ × ℝ, (4:ℝ)^j*ψ ((4:ℝ)^j*(-c+p.1-p.2)) ∂μ) =
    ∫ p : ℝ × ℝ, (4:ℝ)^j*ψ ((4:ℝ)^j*(c+p.1-p.2)) ∂μ
  have he : (∫ p : ℝ × ℝ, (4:ℝ)^j*ψ ((4:ℝ)^j*(c+p.swap.1-p.swap.2)) ∂μ) =
      ∫ p : ℝ × ℝ, (4:ℝ)^j*ψ ((4:ℝ)^j*(c+p.1-p.2)) ∂μ :=
    Measure.measurePreserving_swap.integral_comp' (f := MeasurableEquiv.prodComm)
      (fun p : ℝ × ℝ => (4:ℝ)^j*ψ ((4:ℝ)^j*(c+p.1-p.2)))
  rw [← he]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  change (4:ℝ)^j*ψ ((4:ℝ)^j*(-c+p.1-p.2)) = (4:ℝ)^j*ψ ((4:ℝ)^j*(c+p.swap.1-p.swap.2))
  rw [show (4:ℝ)^j*(-c+p.1-p.2) = -((4:ℝ)^j*(c+p.swap.1-p.swap.2)) by
    simp only [Prod.swap]; ring, hψ _]

/-- A uniform Schwartz-type tail bound for a profile whose argument is a fixed
distance outside the support of the projected difference law. -/
theorem refinedSmoothProfile_tail (ψ : ℝ →ᵇ ℝ) (j : ℕ) {t c δ C M : ℝ}
    (ht : 0 ≤ t) (hδ : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hψ : ∀ y, δ ≤ |y| → |ψ y| ≤ C*|y|^(-M)) (hx : 1+δ ≤ |c|) :
    |refinedSmoothProfile ψ j t c| ≤ (4:ℝ)^j*(C*((4:ℝ)^j*δ)^(-M)) := by
  let S := (4:ℝ)^j
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have ht' : 0 ≤ S := zero_le_one.trans hS
  have h' : ∀ᵐ p ∂((projectionLaw t).prod (projectionLaw t)),
      ‖S*ψ (S*(c+p.1-p.2))‖ ≤ S*(C*(S*δ)^(-M)) := by
    filter_upwards [projection_pair_difference_ae ht] with p hp
    have hfar : δ ≤ |c+p.1-p.2| := by
      have he : |c| ≤ |c+p.1-p.2|+|p.1-p.2| := by
        rw [add_sub_assoc]
        simpa only [add_sub_cancel_right] using abs_sub (c+(p.1-p.2)) (p.1-p.2)
      linarith only [hp,hx,he]
    have hlarge : S*δ ≤ |S*(c+p.1-p.2)| := by
      rw [abs_mul,abs_of_nonneg ht']
      exact mul_le_mul_of_nonneg_left hfar ht'
    rw [norm_mul, Real.norm_of_nonneg ht',Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ ht'
    exact (hψ _ ((le_mul_of_one_le_left hδ.le hS).trans hlarge)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hlarge (neg_nonpos.mpr hM)) hC)
  change |∫ p : ℝ × ℝ, S*ψ (S*(c+p.1-p.2)) ∂((projectionLaw t).prod (projectionLaw t))| ≤ _
  simpa only [S, Real.norm_eq_abs,probReal_univ,mul_one]
    using norm_integral_le_of_norm_le_const h'

/-- The exact zero-state identity for the infinite smoothed law, with the other
three shifts controlled by the spatial tail bound. -/
theorem refinedSmoothProfile_zero_increment (ψ : ℝ →ᵇ ℝ) (j : ℕ) {t δ C M : ℝ}
    (ht : 0 ≤ t) (hδ : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hψe : Function.Even (ψ : ℝ → ℝ)) (hψ : ∀ y, δ ≤ |y| → |ψ y| ≤ C*|y|^(-M))
    (h₁ : 1+δ ≤ normShift t) (h₂ : 1+δ ≤ 3-normShift t) :
    |refinedSmoothProfile ψ (j+1) t 0-refinedSmoothProfile ψ j t 0-2*refinedSmoothRate ψ j t| ≤
      (5/2)*((4:ℝ)^j*(C*((4:ℝ)^j*δ)^(-M))) := by
  rw [refinedSmoothProfile_succ ψ j ht,refinedSmoothRate]
  have he : 2*(refinedSmoothProfile ψ j t (3-2*normShift t)/4) =
      (1/2:ℝ)*refinedSmoothProfile ψ j t (3-2*normShift t) := by ring
  rw [he]
  apply refined_transfer_zero_tail (refinedSmoothProfile_even ψ hψe j t)
  · apply refinedSmoothProfile_tail ψ j ht hδ hC hM hψ
    exact h₁.trans (le_abs_self _)
  · apply refinedSmoothProfile_tail ψ j ht hδ hC hM hψ
    exact h₂.trans (le_abs_self _)
  · apply refinedSmoothProfile_tail ψ j ht hδ hC hM hψ
    linarith [le_abs_self (3:ℝ)]

/-- The true smoothed rate is continuous in the slope. Moving the integral to
the fixed pair of corner-stream laws makes the common dominating bound explicit. -/
theorem refinedSmoothRate_continuousOn (ψ : ℝ →ᵇ ℝ) (j : ℕ) :
    ContinuousOn (refinedSmoothRate ψ j) (Ioi (-1:ℝ)) := by
  let μ := cornerStreamLaw.prod cornerStreamLaw
  let S := (4:ℝ)^j
  let F := fun t (p : CornerStream × CornerStream) =>
    S*ψ (S*(3-2*normShift t+projectionValue t p.1-projectionValue t p.2))/4
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have he (t : ℝ) : refinedSmoothRate ψ j t = ∫ p, F t p ∂μ := by
    let G := fun p : ℝ × ℝ => S*ψ (S*(3-2*normShift t+p.1-p.2))
    have hG : Continuous G := continuous_const.mul (ψ.continuous.comp (by fun_prop))
    have hA := (measurable_projectionValue t).prodMap (measurable_projectionValue t)
    change (∫ p, G p ∂((projectionLaw t).prod (projectionLaw t)))/4 = _
    rw [projectionLaw,Measure.map_prod_map _ _ (measurable_projectionValue t)
      (measurable_projectionValue t),integral_map hA.aemeasurable hG.aestronglyMeasurable,← integral_div]
    rfl
  rw [show refinedSmoothRate ψ j = fun t => ∫ p, F t p ∂μ from funext he]
  have hM (t : ℝ) : Measurable (F t) := by
    dsimp [F]
    have hp₁ := (measurable_projectionValue t).comp
      (measurable_fst : Measurable (Prod.fst : CornerStream × CornerStream → CornerStream))
    have hp₂ := (measurable_projectionValue t).comp
      (measurable_snd : Measurable (Prod.snd : CornerStream × CornerStream → CornerStream))
    exact (measurable_const.mul (ψ.continuous.measurable.comp (by fun_prop))).div_const _
  have hB (t : ℝ) (p : CornerStream × CornerStream) : ‖F t p‖ ≤ S*‖ψ‖/4 := by
    dsimp [F]
    rw [abs_div,abs_mul,abs_of_nonneg hS,show |(4:ℝ)|=4 by norm_num]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) hS) (by norm_num)
  have hc (ω : CornerStream) : ContinuousOn (fun t => projectionValue t ω) (Ioi (-1:ℝ)) := by
    unfold projectionValue
    apply ContinuousOn.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      (continuousOn_const.add continuousOn_id)
    intro t ht
    change (1:ℝ)+t ≠ 0
    exact ne_of_gt (by linarith [mem_Ioi.mp ht])
  have ht : ContinuousOn normShift (Ioi (-1:ℝ)) := by
    unfold normShift
    apply ContinuousOn.div (continuousOn_const.mul continuousOn_id) (continuousOn_const.add continuousOn_id)
    intro t ht
    change (1:ℝ)+t ≠ 0
    exact ne_of_gt (by linarith [mem_Ioi.mp ht])
  apply continuousOn_of_dominated (bound := fun _ => S*‖ψ‖/4)
    (fun t _ => (hM t).aestronglyMeasurable)
    (fun t _ => Filter.Eventually.of_forall (hB t)) (integrable_const _)
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp [F]
  apply ContinuousOn.div_const
  apply continuousOn_const.mul (ψ.continuous.comp_continuousOn _)
  exact continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.mul ht)).add (hc p.1)).sub (hc p.2))

end Favard
