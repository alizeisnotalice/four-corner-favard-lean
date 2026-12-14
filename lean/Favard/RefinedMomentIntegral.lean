import Favard.RefinedMomentTests

/-! Combining the weighted bin square and inverse tests for each actual mixed cost. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

theorem refined_early_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {d : ℕ → ℝ → ℝ}
    (hd : ∀ᵐ t ∂μ, ∀ j, 0 < d j t) {i k m : ℕ} (hi : i ≤ m) {P V C : ℝ}
    (hP : 1 ≤ P) (hV : 1 ≤ V) (hC : 0 ≤ C)
    (hQ : refinedTest μ (smoothQ d i m) ((1+μ.real univ)*V))
    (hI : Integrable (smoothMixed d i k m) μ) (h : refinedEarlyTest μ d i k m P C) :
    (∫ t, smoothMixed d i k m t ∂μ) ≤ C*(C+1+μ.real univ)*P*V*refinedK1^m := by
  obtain ⟨R,hR,hw,hloc,hang⟩ := h
  let Q := smoothQ d i m
  let F := refinedRho^m
  let T := refinedTau^m
  let Y := refinedInverseQuota P m i
  let w := fun t => refinedWeight (Q t) (d m t) (R t)
  let f := fun t => w t * (smoothX d k m t^2/(d m t^(1/3:ℝ)*R t^(2/3:ℝ)) + smoothQ d m (k+1) t^refinedP/F)
  let g := fun t => R t/T + (Q t^refinedP*d i t^refinedR)/Y
  let Z := T^refinedB*Y^refinedA*V^(1-refinedA-refinedB)
  have hT : 0 < T := by dsimp [T]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hY : 0 < Y := by dsimp [Y,refinedInverseQuota]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hlocal : (∫ t, smoothMixed d i k m t ∂μ) ≤ F^(1-refinedH)*(C*∫ t,w t ∂μ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hloc.2 (by positivity))
    rw [show F^(1-refinedH)*(∫ t,f t ∂μ) = _ from (integral_const_mul _ _).symm]
    apply integral_mono_ae hI (hloc.1.const_mul _)
    filter_upwards [hd,hR] with t ht hr
    have hq : 0 < Q t := div_pos (ht _) (ht _)
    have hTn : 0 < smoothQ d m (k+1) t := div_pos (ht _) (ht _)
    have hX : 0 ≤ smoothX d k m t := div_nonneg (abs_nonneg _) (ht m).le
    have he : smoothQ d i (k+1) t=Q t*smoothQ d m (k+1) t := by
      dsimp [Q,smoothQ]; field_simp [(ht m).ne']
    change smoothMixed d i k m t ≤ F^(1-refinedH)*f t
    unfold smoothMixed; rw [he]
    simpa [f,w,mul_assoc] using refined_early_local hq.le (ht m) hr hX hTn.le hF
  have hangular : (∫ t,w t ∂μ) ≤ Z*(C+1+μ.real univ) := by
    have hnorm : (∫ t, Q t/V ∂μ) ≤ 1+μ.real univ := by
      rw [integral_div]; exact (div_le_iff₀ (zero_lt_one.trans_le hV)).mpr hQ.2
    have hint : Integrable (fun t => g t+Q t/V) μ := hang.1.add (hQ.1.div_const _)
    have h' : (∫ t,w t ∂μ) ≤ Z*∫ t,g t+Q t/V ∂μ := by
      rw [← integral_const_mul]; apply integral_mono_ae hw (hint.const_mul _)
      filter_upwards [hd,hR] with t ht hr
      have hq : 0 < Q t := div_pos (ht i) (ht m)
      have he : Q t*d m t = d i t := div_mul_cancel₀ _ (ht m).ne'
      change refinedWeight (Q t) (d m t) (R t) ≤ Z*(g t+Q t/V)
      rw [refined_weight_factorization hq (ht m),he]
      exact refined_normalize_three hr.le (mul_nonneg (Real.rpow_nonneg hq.le refinedP) (Real.rpow_nonneg (ht i).le refinedR)) hq.le hT hY (zero_lt_one.trans_le hV)
        (by norm_num [refinedB]) (by norm_num [refinedA]) (by norm_num [refinedA,refinedB]) (by ring)
    apply h'.trans; apply mul_le_mul_of_nonneg_left _ hZ
    rw [integral_add hang.1 (hQ.1.div_const _)]
    exact (add_le_add hang.2 hnorm).trans_eq (by ring)
  have hscale := refined_early_scale hi hP hV
  apply hlocal.trans
  calc
    _ ≤ F^(1-refinedH)*(C*(Z*(C+1+μ.real univ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hangular hC) (by positivity)
    _ = C*(C+1+μ.real univ)*(F^(1-refinedH)*Z) := by ring
    _ ≤ C*(C+1+μ.real univ)*(P*V*refinedK1^m) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

theorem refined_late_integral_at {μ : Measure ℝ} {d : ℕ → ℝ → ℝ} (hd : ∀ᵐ t ∂μ, ∀ j, 0 < d j t)
    {i k m : ℕ} {σ C : ℝ} (hσ : 0 < σ) (hI : Integrable (smoothMixed d i k m) μ)
    (h : refinedLateTestAt μ d i k m σ C) :
    (∫ t, smoothMixed d i k m t ∂μ) ≤ (σ^refinedH * refinedRho^(1-refinedH))^m*C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h.2 (by positivity))
  rw [← integral_const_mul]
  apply integral_mono_ae hI (h.1.const_mul _)
  filter_upwards [hd] with t ht
  have hQ (j : ℕ) : 0 ≤ smoothQ d j (k+1) t := div_nonneg (ht j).le (ht _).le
  have hX : 0 ≤ smoothX d k m t := div_nonneg (abs_nonneg _) (ht _).le
  simpa only [smoothMixed,refined_late_scale_at hσ.le] using refined_late_local (hQ i) (hQ m) hX
    (by positivity : 0 < refinedRho^m) (by positivity : 0 < σ^m)

theorem refined_late_integral {μ : Measure ℝ} {d : ℕ → ℝ → ℝ} (hd : ∀ᵐ t ∂μ, ∀ j, 0 < d j t)
    {i k m : ℕ} {C : ℝ} (hI : Integrable (smoothMixed d i k m) μ) (h : refinedLateTest μ d i k m C) :
    (∫ t, smoothMixed d i k m t ∂μ) ≤ refinedK2^m*C :=
  refined_late_integral_at hd (by norm_num) hI h

end Favard
