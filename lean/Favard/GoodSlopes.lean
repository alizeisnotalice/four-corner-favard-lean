import Favard.Stopping
import Favard.AveragedEnergy

/-! Integrate a stopping estimate with a common nonnegative error. On slopes
where the error exceeds one, the hull bound pays for the entire projection. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard

theorem stopping_with_error {n : ℕ} (hn : 0 < n) {t H e : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hg : e ≤ 1 → stopBudget n t H) :
    (n:ℝ) * slopeLength n t ≤ 114688*H + 2*n*e := by
  by_cases h : e ≤ 1
  · exact (stopBudget_bound hn ht hu (hg h)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hs := (slopeLength_le n ht).trans (by linarith : 1+t ≤ 2)
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg (α := ℝ) n)]

/-- Both hypotheses need hold only almost everywhere on the integration interval. -/
theorem integrate_stopping_error {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) {H e : ℝ → ℝ}
    (hi : IntegrableOn H (Ioc a b)) (hei : IntegrableOn e (Ioc a b))
    (hg : ∀ᵐ t ∂volume.restrict (Ioc a b),
      0 ≤ H t ∧ 0 ≤ e t ∧ (e t ≤ 1 → stopBudget n t (H t))) :
    (n:ℝ) * (∫ t in a..b, slopeLength n t) ≤
      114688*(∫ t in a..b, H t) + 2*n*(∫ t in a..b, e t) := by
  simp only [intervalIntegral.integral_of_le hab]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (hei.const_mul _)]
  apply integral_mono_ae (((continuous_slopeLength n).intervalIntegrable a b).1.const_mul _)
  · exact (hi.const_mul _).add (hei.const_mul _)
  · filter_upwards [hg, ae_restrict_mem measurableSet_Ioc] with t h ht
    exact stopping_with_error hn (ha.trans ht.1.le) (ht.2.trans hb) h.1 h.2.1 h.2.2

/-- On a near shell a single reciprocal envelope controls the short energy.
Both rate ratios are dimensionless, and the tilt is positive everywhere on the shell. -/
theorem short_ratio_of_envelope (j : ℕ) {t a D M : ℝ} (ha : 0 < a)
    (ht : 1/2+a ≤ t) (hu : t ≤ 1) (hD : 0 < D) (hM : 1 ≤ M)
    (hupp : ∀ i < j, energyIncrement i t / tilt t ≤ M)
    (hrec : tilt t / D ≤ M) :
    energy j t / D ≤ (2/a + 2*j)*M^2 := by
  have hp : 0 < tilt t := div_pos (by linarith) (by linarith)
  have hp' : a/2 ≤ tilt t := by
    apply (le_div_iff₀ (by linarith : 0 < 1+t)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hu ha.le]
  have h1 : 1/D ≤ (2/a)*M^2 := by
    have h := (div_le_iff₀ hD).mp hrec
    have haD : a ≤ 2*M*D := by linarith
    apply (div_le_iff₀ hD).mpr
    field_simp
    have hM2 : M ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (zero_le_one.trans hM)]
    nlinarith [mul_le_mul_of_nonneg_right hM2 hD.le]
  have hi (i : ℕ) (hi : i < j) : energyIncrement i t / D ≤ M^2 := by
    apply (div_le_iff₀ hD).mpr
    exact ((div_le_iff₀ hp).mp (hupp i hi)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hrec) (zero_le_one.trans hM)])
  have hs := Finset.sum_le_sum (s := Finset.range j) (fun i h => hi i (Finset.mem_range.mp h))
  rw [← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [energy_eq_sum, add_div, mul_div_assoc, add_mul]
  linarith


theorem stopBudget_mono {n : ℕ} {t H H' : ℝ} (hs : stopBudget n t H) (hh : H ≤ H') :
    stopBudget n t H' := by
  refine ⟨hs.1.trans hh, ?_⟩
  intro m hm hmn V hV
  obtain ⟨q, hq, h, hq'⟩ := hs.2 m hm hmn V hV
  exact ⟨q, hq, h, hq'.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩

/-- The near-shell estimate from a square-integrable envelope and a
common localization error. Constants do not depend on the shell or depth. -/
theorem near_from_square_envelope {n j : ℕ} (hn : 0 < n) {a C : ℝ}
    (ha : 0 < a) (hb : a ≤ 1/4) {D M e : ℝ → ℝ}
    (hi : IntervalIntegrable (fun t => M t^2) volume (1/2+a) (1/2+2*a))
    (hei : IntervalIntegrable e volume (1/2+a) (1/2+2*a))
    (hM : (∫ t in (1/2+a)..(1/2+2*a), M t^2) ≤ C*a)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc (1/2+a) (1/2+2*a)), 0 ≤ e t ∧
      0 < D t ∧ 1 ≤ M t ∧ tilt t / D t ≤ M t ∧
      (∀ i < j, energyIncrement i t / tilt t ≤ M t) ∧
      (e t ≤ 1 → stopBudget n t (1 + energy j t / D t))) :
    (n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), slopeLength n t) ≤
      114688*(a + 2*C + 2*j*C*a) + 2*n*(∫ t in (1/2+a)..(1/2+2*a), e t) := by
  let H := fun t => 1 + (2/a+2*j)*M t^2
  have hHi : IntervalIntegrable H volume (1/2+a) (1/2+2*a) :=
    intervalIntegrable_const.add (hi.const_mul _)
  have hn' : 0 ≤ 2/a + 2*(j:ℝ) := by positivity
  have hij : (1/2:ℝ)+a ≤ 1/2+2*a := by linarith
  have hs := integrate_stopping_error hn (by linarith : 0 ≤ 1/2+a)
    hij (by linarith : 1/2+2*a ≤ 1) hHi.1 hei.1 (by
      filter_upwards [hg, ae_restrict_mem measurableSet_Ioc] with t h ht
      obtain ⟨he, hD, hm, hrec, hupp, hB⟩ := h
      refine ⟨by dsimp [H]; positivity, he, fun h => stopBudget_mono (hB h) ?_⟩
      exact add_le_add_right (short_ratio_of_envelope j ha ht.1.le (by linarith [ht.2])
        hD hm hupp hrec) 1)
  have hInt : (∫ t in (1/2+a)..(1/2+2*a), H t) ≤ a + 2*C + 2*j*C*a := by
    dsimp [H]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    have hh : (2/a+2*(j:ℝ))*(C*a) = 2*C + 2*j*C*a := by field_simp
    linarith only [mul_le_mul_of_nonneg_left hM hn', hh]
  linarith only [hs,hInt]

end Favard
