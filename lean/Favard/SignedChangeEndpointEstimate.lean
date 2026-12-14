import Favard.SignedChangeWordChart

/-! The angular endpoint estimate after fine-pulse cancellation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Favard

set_option maxHeartbeats 1200000

private theorem shellChangeLabels_index {k j : ℕ} {b : ℝ} (h : j ∈ shellChangeLabels k b) : j < 4^k := by
  classical
  exact Finset.mem_range.mp ((Finset.filter_subset _ _) h)

private def segmentMeasure (J : Fin 3) : Measure ℝ :=
  volume.restrict (Ioc (pulseSegment J).lo (pulseSegment J).hi)

private instance (J : Fin 3) : IsFiniteMeasure (segmentMeasure J) :=
  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

private theorem ae_segmentPair (J K : Fin 3) :
    ∀ᵐ w : ℝ × ℝ ∂(segmentMeasure J).prod (segmentMeasure K),
      w.1 ∈ Icc (pulseSegment J).lo (pulseSegment J).hi ∧ w.2 ∈ Icc (pulseSegment K).lo (pulseSegment K).hi := by
  have hF : ∀ᵐ w : ℝ × ℝ ∂(segmentMeasure J).prod (segmentMeasure K),
      w.1 ∈ Ioc (pulseSegment J).lo (pulseSegment J).hi :=
    (Measure.quasiMeasurePreserving_fst (μ := segmentMeasure J) (ν := segmentMeasure K)).tendsto_ae.eventually
      (p := fun y : ℝ => y ∈ Ioc (pulseSegment J).lo (pulseSegment J).hi) (ae_restrict_mem measurableSet_Ioc)
  have hS : ∀ᵐ w : ℝ × ℝ ∂(segmentMeasure J).prod (segmentMeasure K),
      w.2 ∈ Ioc (pulseSegment K).lo (pulseSegment K).hi :=
    (Measure.quasiMeasurePreserving_snd (μ := segmentMeasure J) (ν := segmentMeasure K)).tendsto_ae.eventually
      (p := fun y : ℝ => y ∈ Ioc (pulseSegment K).lo (pulseSegment K).hi) (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hF,hS] with w hw hw'
  exact ⟨Ioc_subset_Icc_self hw,Ioc_subset_Icc_self hw'⟩

private theorem frozen_denom_one (l m i j : ℕ) {r : ℝ} (hr : |r| ≤ 1/2) :
    1 ≤ 4-prefixCoeff l i-prefixCoeff m j-changeScale l*r := by
  have h := changeDenom_lower (prefixCoeff_two_thirds l i) (prefixCoeff_two_thirds m j)
    (changeScale_mem l) (changeScale_mem m) hr (show |(0:ℝ)| ≤ 1/2 by norm_num)
  unfold changeDenom at h
  simp only [mul_zero,sub_zero] at h
  linarith only [h]

private theorem integrable_chart_bounded {u v b : ℝ} (hb : 0 < b) (hu : b ≤ u) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (J K : Fin 3) (s z : ℝ) (hs : 0 ≤ s) (hz : 0 ≤ z)
    {P D : ℝ × ℝ → ℝ} (hP : Measurable P) (hD : Measurable D)
    (hD₁ : ∀ w : ℝ × ℝ, w.1 ∈ Icc (pulseSegment J).lo (pulseSegment J).hi →
      w.2 ∈ Icc (pulseSegment K).lo (pulseSegment K).hi → 1 ≤ D w) :
    Integrable (fun w => s*z*(P w)^2/(D w) * (Ioc u v).indicator g (P w))
      ((segmentMeasure J).prod (segmentMeasure K)) := by
  refine (integrable_const (μ := (segmentMeasure J).prod (segmentMeasure K)) (s*z*(4*b^2))).mono'
    (((measurable_const.mul (hP.pow_const _)).div hD).mul ((hg.indicator measurableSet_Ioc).comp hP)).aestronglyMeasurable ?_
  filter_upwards [ae_segmentPair J K] with w hw
  by_cases hp : P w ∈ Ioc u v
  · rw [indicator_of_mem hp,Real.norm_eq_abs,abs_mul,abs_div,
      abs_of_nonneg (mul_nonneg (mul_nonneg hs hz) (sq_nonneg _)),
      abs_of_nonneg (show 0 ≤ D w from (zero_le_one.trans (hD₁ _ hw.1 hw.2)))]
    have hsq : (P w)^2 ≤ (2*b)^2 :=
      pow_le_pow_left₀ (hb.le.trans (hu.trans hp.1.le)) (hp.2.trans hv) 2
    have hd : 0 < D w := zero_lt_one.trans_le (hD₁ _ hw.1 hw.2)
    calc
      _ ≤ s*z*(P w)^2 / D w := mul_le_of_le_one_right (div_nonneg (by positivity) hd.le) (hgI _ hp)
      _ ≤ s*z*(P w)^2 := div_le_self (by positivity) (hD₁ _ hw.1 hw.2)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hs hz)]
  · rw [indicator_of_notMem hp,mul_zero,norm_zero]
    positivity

private theorem integrable_changeSumTerm {u v b : ℝ} (hb : 0 < b) (hu : b ≤ u) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (l m i j : ℕ) (J K : Fin 3) :
    Integrable (fun w : ℝ × ℝ => changeSumTerm l m i j u v g (pulseSegment J).center w.1 (pulseSegment K).center w.2)
      ((segmentMeasure J).prod (segmentMeasure K)) := by
  exact integrable_chart_bounded hb hu hv hg hgI J K _ _ (changeScale_pos _).le (changeScale_pos _).le
    (P := fun w => changeChartSlope (changeMesh l i) (changeMesh m j) (prefixCoeff l i) (prefixCoeff m j)
      (changeScale l) (changeScale m) (pulseSegment J).center (pulseSegment K).center w.1 w.2)
    (D := fun w => changeDenom (prefixCoeff l i) (prefixCoeff m j) (changeScale l) (changeScale m) w.1 w.2)
    (by unfold changeChartSlope changeDenom; fun_prop) (by unfold changeDenom; fun_prop)
    (fun w hr hR => (show (1:ℝ) ≤ 5/3 by norm_num).trans <|
      changeDenom_lower (prefixCoeff_two_thirds _ _) (prefixCoeff_two_thirds _ _) (changeScale_mem _)
        (changeScale_mem _) (pulseSegment_radius hr) (pulseSegment_radius hR))

private theorem integrable_changeFrozenTerm {u v b : ℝ} (hb : 0 < b) (hu : b ≤ u) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (l m i j : ℕ) (J K : Fin 3) :
    Integrable (fun w : ℝ × ℝ => changeFrozenTerm l m i j u v g (pulseSegment J).center w.1)
      ((segmentMeasure J).prod (segmentMeasure K)) := by
  exact integrable_chart_bounded hb hu hv hg hgI J K _ _ (changeScale_pos _).le (changeScale_pos _).le
    (P := fun w => (changeMesh l i+changeMesh m j+changeScale l*(pulseSegment J).center) /
      (4-prefixCoeff l i-prefixCoeff m j-changeScale l*w.1))
    (D := fun w => 4-prefixCoeff l i-prefixCoeff m j-changeScale l*w.1)
    (by fun_prop) (by fun_prop) (fun _ hr _ => frozen_denom_one _ _ _ _ (pulseSegment_radius hr))

private theorem integral_frozen_cancel (l m i j : ℕ) (J : Fin 3) (u v : ℝ) (g : ℝ → ℝ) :
    (∑ K : Fin 3, (pulseSign J*pulseSign K) *
      ∫ r in (pulseSegment J).lo..(pulseSegment J).hi, ∫ _R in (pulseSegment K).lo..(pulseSegment K).hi,
        changeFrozenTerm l m i j u v g (pulseSegment J).center r) = 0 := by
  simp only [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  rw [show (fun K : Fin 3 => (pulseSign J*pulseSign K)*(((pulseSegment K).hi-(pulseSegment K).lo) *
        ∫ r in (pulseSegment J).lo..(pulseSegment J).hi, changeFrozenTerm l m i j u v g (pulseSegment J).center r)) =
      (fun K : Fin 3 => (pulseSign J*(∫ r in (pulseSegment J).lo..(pulseSegment J).hi,
        changeFrozenTerm l m i j u v g (pulseSegment J).center r)) *
        (pulseSign K*((pulseSegment K).hi-(pulseSegment K).lo))) by ext K; ring,
    ← Finset.mul_sum, pulseSegment_signed_length, mul_zero]

private def endpointChartError (l m i j : ℕ) (u v : ℝ) (g : ℝ → ℝ) (J K : Fin 3) (w : ℝ × ℝ) : ℝ :=
  changeSumTerm l m i j u v g (pulseSegment J).center w.1 (pulseSegment K).center w.2 -
    changeFrozenTerm l m i j u v g (pulseSegment J).center w.1

private theorem integral_wordPair_frozen {l m i j : ℕ} (hi : i < 4^l) (hj : j < 4^m)
    {u v b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    (∫ p in Ioc u v, g p*changeWordPair l m i j p) =
      ∑ J : Fin 3, ∑ K : Fin 3, (pulseSign J*pulseSign K) *
        ∫ w, endpointChartError l m i j u v g J K w ∂(segmentMeasure J).prod (segmentMeasure K) := by
  rw [integral_changeWordPair_chart hi hj (hb.trans_le hu) huv (by linarith only [hv,hb']) hg hgI]
  apply Finset.sum_congr rfl
  intro J _
  simp_rw [endpointChartError, integral_sub (integrable_changeSumTerm hb hu hv hg hgI l m i j J _)
    (integrable_changeFrozenTerm hb hu hv hg hgI l m i j J _), mul_sub, Finset.sum_sub_distrib]
  simp_rw [integral_prod _ (integrable_changeSumTerm hb hu hv hg hgI l m i j J _),
    integral_prod _ (integrable_changeFrozenTerm hb hu hv hg hgI l m i j J _)]
  simp only [segmentMeasure, ← intervalIntegral.integral_of_le (pulseSegment_order _)]
  rw [integral_frozen_cancel,sub_zero]

private theorem sum_mem_cut {F W : Finset ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (∑ j ∈ F, if j ∈ W then c else 0) ≤ (W.card : ℝ)*c := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hsub : F.filter (fun j => j ∈ W) ⊆ W := fun j hj => (Finset.mem_filter.mp hj).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hc

private def chartErrorCost (l m : ℕ) (b : ℝ) :=
  changeScale l*changeScale m *
    ((shellChangeLabels m b).card*(18*b*changeScale m) + 2*(24576*Real.sqrt (b*(4:ℝ)^m))*(4*b^2))

private theorem sum_chartError_le {l m i : ℕ} {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    (hz : changeScale m ≤ 32*b) {g : ℝ → ℝ} (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b)
    (J K : Fin 3) (w : ℝ × ℝ)
    (hr : w.1 ∈ Icc (pulseSegment J).lo (pulseSegment J).hi)
    (hR : w.2 ∈ Icc (pulseSegment K).lo (pulseSegment K).hi) :
    |∑ j ∈ shellChangeLabels m b, endpointChartError l m i j u v g J K w| ≤ chartErrorCost l m b := by
  classical
  let F := shellChangeLabels m b
  let U := changeBoundaryWords l m i (pulseSegment J).center w.1 u
  let V := changeBoundaryWords l m i (pulseSegment J).center w.1 v
  have hU := changeBoundaryWords_card hb hb' (w := u) (l := l) (i := i) ⟨hu,huv.trans hv⟩
    (pulseSegment_center J).1 (pulseSegment_radius hr) hz
  have hV := changeBoundaryWords_card hb hb' (w := v) (l := l) (i := i) ⟨hu.trans huv,hv⟩
    (pulseSegment_center J).1 (pulseSegment_radius hr) hz
  have hcut (W : Finset ℕ) (hW : (W.card : ℝ) ≤ 24576*Real.sqrt (b*(4:ℝ)^m)) :
      (∑ j ∈ F, if j ∈ W then 4*b^2 else 0) ≤ (24576*Real.sqrt (b*(4:ℝ)^m))*(4*b^2) :=
    (sum_mem_cut (by positivity)).trans (mul_le_mul_of_nonneg_right hW (by positivity))
  calc
    _ ≤ ∑ j ∈ F, |endpointChartError l m i j u v g J K w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ F, changeScale l*changeScale m*(18*b*changeScale m +
        (if j ∈ U then 4*b^2 else 0) + (if j ∈ V then 4*b^2 else 0)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact changeSum_freeze_bound hb hb' hu huv hv (shellChangeLabels_index hj) (pulseSegment_radius hr)
        (by rw [abs_of_nonneg (by have := (pulseSegment_center K).1; linarith)]; exact (pulseSegment_center K).2)
        (pulseSegment_radius hR) hgI hLip
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold chartErrorCost
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (changeScale_pos _).le (changeScale_pos _).le)
      linarith only [hcut U hU,hcut V hV]

private theorem chartErrorCost_nonneg (l m : ℕ) {b : ℝ} (hb : 0 < b) : 0 ≤ chartErrorCost l m b := by
  unfold chartErrorCost
  have := changeScale_pos l
  have := changeScale_pos m
  positivity

private theorem integrated_chartError_bound {l m i : ℕ} {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    (hz : changeScale m ≤ 32*b) {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) (J K : Fin 3) :
    |∑ j ∈ shellChangeLabels m b, ∫ w, endpointChartError l m i j u v g J K w
      ∂(segmentMeasure J).prod (segmentMeasure K)| ≤ chartErrorCost l m b := by
  have hi (j : ℕ) : Integrable (endpointChartError l m i j u v g J K)
      ((segmentMeasure J).prod (segmentMeasure K)) :=
    (integrable_changeSumTerm hb hu hv hg hgI _ _ _ _ _ _).sub (integrable_changeFrozenTerm hb hu hv hg hgI _ _ _ _ _ _)
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _w : ℝ × ℝ, chartErrorCost l m b ∂(segmentMeasure J).prod (segmentMeasure K) := by
      apply integral_mono_ae (integrable_finsetSum _ (fun j _ => hi j)).abs (integrable_const _)
      filter_upwards [ae_segmentPair J K] with w hw
      exact sum_chartError_le hb hb' hu huv hv hz hgI hLip J K w hw.1 hw.2
    _ ≤ _ := by
      rw [integral_prod _ (integrable_const _)]
      simp only [segmentMeasure,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      change volume.real (Ioc (pulseSegment J).lo (pulseSegment J).hi) *
        (volume.real (Ioc (pulseSegment K).lo (pulseSegment K).hi) * chartErrorCost l m b) ≤ _
      rw [Real.volume_real_Ioc_of_le (pulseSegment_order J),Real.volume_real_Ioc_of_le (pulseSegment_order K)]
      have hlen (A : Fin 3) : (pulseSegment A).hi-(pulseSegment A).lo ≤ 1 := by
        fin_cases A <;> norm_num [pulseSegment]
      have hlen₀ (A : Fin 3) : 0 ≤ (pulseSegment A).hi-(pulseSegment A).lo :=
        sub_nonneg.mpr (pulseSegment_order A)
      calc
        _ ≤ 1*(1*chartErrorCost l m b) := mul_le_mul (hlen _) (mul_le_mul_of_nonneg_right (hlen _)
          (chartErrorCost_nonneg _ _ hb)) (mul_nonneg (hlen₀ _) (chartErrorCost_nonneg _ _ hb)) zero_le_one
        _ = _ := by ring

private theorem changeWordPair_sum_le {l m i : ℕ} (hi : i < 4^l) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    (hz : changeScale m ≤ 32*b) {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    |∑ j ∈ shellChangeLabels m b, ∫ p in Ioc u v, g p*changeWordPair l m i j p| ≤ 9*chartErrorCost l m b := by
  rw [Finset.sum_congr rfl (fun j hj => integral_wordPair_frozen hi (shellChangeLabels_index hj)
    hb hb' hu huv hv hg hgI), Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := shellChangeLabels m b) (t := Finset.univ), ← Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ J : Fin 3, ∑ K : Fin 3, |(pulseSign J*pulseSign K) *
        ∑ j ∈ shellChangeLabels m b, ∫ w, endpointChartError l m i j u v g J K w
          ∂(segmentMeasure J).prod (segmentMeasure K)| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _J : Fin 3, ∑ _K : Fin 3, chartErrorCost l m b := by
      apply Finset.sum_le_sum
      intro J _
      apply Finset.sum_le_sum
      intro K _
      rw [abs_mul,abs_mul,pulseSign_abs,pulseSign_abs,one_mul,one_mul]
      exact integrated_chartError_bound hb hb' hu huv hv hz hg hgI hLip J K
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The signed angular average of the actual reflected endpoint pair enjoys
fine-scale cancellation, uniformly in the coarse depth. -/
theorem signedEndpointPair_angular_bound (l m : ℕ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    (hlm : l ≤ m) {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    |∫ p in Ioc u v, g p*signedEndpointPair l m (signedSlope p)| ≤
      if changeScale l ≤ 32*b then 100000000*b^4*Real.sqrt (changeScale m/b) else 0 := by
  rw [signedEndpointPair_angular_words l m hb hb' hu hv hg hgI]
  split_ifs with hs
  · have hM : (4:ℝ)^l ≤ (4:ℝ)^m := pow_le_pow_right₀ (by norm_num) hlm
    have hzm : changeScale m ≤ changeScale l := by
      unfold changeScale
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hM
    have hz := hzm.trans hs
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ shellChangeLabels l b, 9*chartErrorCost l m b := by
        exact Finset.sum_le_sum (fun i hi => changeWordPair_sum_le (shellChangeLabels_index hi) hb hb' hu huv hv hz hg hgI hLip)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        let s := changeScale l
        let z := changeScale m
        have hs₀ : 0 < s := changeScale_pos l
        have hz₀ : 0 < z := changeScale_pos m
        have hc₁ : ((shellChangeLabels l b).card:ℝ)*s ≤ 42*b := by simpa [s,changeScale,div_eq_mul_inv] using shellChangeLabels_card l hb hb'
        have hc₂ : ((shellChangeLabels m b).card:ℝ)*z ≤ 42*b := by simpa [z,changeScale,div_eq_mul_inv] using shellChangeLabels_card m hb hb'
        have hR : z*Real.sqrt (b*(4:ℝ)^m) = b*Real.sqrt (z/b) := by
          have hsq₁ := Real.sq_sqrt (show 0 ≤ b*(4:ℝ)^m by positivity)
          have hsq₂ := Real.sq_sqrt (show 0 ≤ z/b from div_nonneg hz₀.le hb.le)
          have hzM : z*(4:ℝ)^m = 1 := by simp [z,changeScale,div_eq_mul_inv]
          have hzdiv : b*(z/b) = z := by field_simp
          suffices H : (z*Real.sqrt (b*(4:ℝ)^m))^2 = (b*Real.sqrt (z/b))^2 by
            exact le_antisymm (le_of_sq_le_sq H.le (by positivity)) (le_of_sq_le_sq H.ge (by positivity))
          calc
            _ = (z*(4:ℝ)^m)*z*b := by rw [mul_pow,hsq₁]; ring
            _ = b*(b*(z/b)) := by rw [hzM,hzdiv]; ring
            _ = _ := by rw [mul_pow,hsq₂]; ring
        have hzR : z ≤ 6*b*Real.sqrt (z/b) := by
          have hzr := Real.sq_sqrt (show 0 ≤ z/b from div_nonneg hz₀.le hb.le)
          have hz' : z ≤ 32*b := hz
          have hq : Real.sqrt (z/b) ≤ 6 := (Real.sqrt_le_iff).mpr ⟨by norm_num,
            (div_le_iff₀ hb).mpr (by nlinarith only [hz',hb])⟩
          have h := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (z/b))
          rw [← pow_two,hzr] at h
          have hm := (div_le_iff₀ hb).mp h
          linarith only [hm]
        change ((shellChangeLabels l b).card : ℝ) *
          (9*(s*z*((shellChangeLabels m b).card*(18*b*z) + 2*(24576*Real.sqrt (b*(4:ℝ)^m))*(4*b^2)))) ≤ _
        calc
          _ = 9*(((shellChangeLabels l b).card:ℝ)*s)*
              ((((shellChangeLabels m b).card:ℝ)*z)*(18*b*z) +
                2*24576*(z*Real.sqrt (b*(4:ℝ)^m))*(4*b^2)) := by ring
          _ ≤ 9*(42*b)*((42*b)*(18*b*z)+2*24576*(z*Real.sqrt (b*(4:ℝ)^m))*(4*b^2)) := by
            gcongr
          _ ≤ _ := by
            rw [hR]
            have h := mul_le_mul_of_nonneg_left hzR (show 0 ≤ 9*(42*b)*((42*b)*(18*b)) by positivity)
            nlinarith only [h,mul_nonneg (pow_nonneg hb.le 4) (Real.sqrt_nonneg (z/b))]
  · have hempty : shellChangeLabels l b = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨i,hi⟩
      exact hs (shellChangeLabels_geometry l hb hb' hi).1
    simp [hempty]

end Favard
