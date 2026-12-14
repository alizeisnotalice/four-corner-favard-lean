import Favard.Band

/-! Mass convergence and vanishing tails imply concentration at the left endpoint. -/

open MeasureTheory Set Filter Topology

namespace Favard

private theorem intervalIntegrable_on_subinterval {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (1 / 2 : ℝ) 1)) {a b : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable g volume a b :=
  (hg.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

private theorem abs_integral_slope_mul_le {n : ℕ} (hc : Continuous (slopeLength n))
    (hp : ∀ t, 0 ≤ slopeLength n t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (1 / 2 : ℝ) 1)) {a b D : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hD : ∀ t ∈ Icc a b, |g t| ≤ D) :
    |∫ t in a..b, slopeLength n t * g t| ≤ D * ∫ t in a..b, slopeLength n t := by
  calc
    |∫ t in a..b, slopeLength n t * g t| ≤ ∫ t in a..b, |slopeLength n t * g t| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, D * slopeLength n t := by
      apply intervalIntegral.integral_mono_on hab
      · exact intervalIntegrable_on_subinterval (hc.continuousOn.mul hg).abs ha hab hb
      · exact (continuous_const.mul hc).intervalIntegrable _ _
      · intro t ht
        rw [abs_mul, abs_of_nonneg (hp t), mul_comm D]
        exact mul_le_mul_of_nonneg_left (hD t ht) (hp t)
    _ = D * ∫ t in a..b, slopeLength n t := intervalIntegral.integral_const_mul D _

private theorem tendsto_band_zero_of_zero_left
    (hc : ∀ n, Continuous (slopeLength n))
    (hp : ∀ n t, 0 ≤ slopeLength n t)
    (hm : Tendsto (fun n : ℕ => (n : ℝ) * band n (fun _ => 1) / Real.log n)
      atTop (𝓝 (9 / 4)))
    (he : ∀ c : ℝ, 1 / 2 < c → c < 1 →
      Tendsto (fun n : ℕ => (n : ℝ) * (∫ t in c..1, slopeLength n t) / Real.log n)
        atTop (𝓝 0))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (1 / 2 : ℝ) 1))
    (hg0 : g (1 / 2) = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) * band n g / Real.log n) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M := max B 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hM (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) : |g t| ≤ M :=
    (by simpa only [Real.norm_eq_abs] using hB t ht : |g t| ≤ B).trans (le_max_left B 1)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hleft : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousWithinAt_iff.1 (hg _ hleft)
    (ε / 6) (by positivity)
  let c : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
  have hc0 : 1 / 2 < c := lt_add_of_pos_right _ (lt_min (by positivity) (by norm_num))
  have hc1 : c < 1 := by
    dsimp [c]
    linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
  have hsmall (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) c) : |g t| ≤ ε / 6 := by
    have hdist : dist t (1 / 2 : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have ht' : t ≤ c := ht.2
      dsimp [c] at ht'
      linarith [min_le_left (δ / 2) (1 / 4 : ℝ)]
    have ht' : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨ht.1, ht.2.trans hc1.le⟩
    exact le_of_lt (by simpa only [Real.dist_eq, hg0, sub_zero] using hlocal ht' hdist)
  have hmass : ∀ᶠ n : ℕ in atTop, (n : ℝ) * band n (fun _ => 1) / Real.log n < 3 :=
    hm.eventually (gt_mem_nhds (by norm_num : (9 / 4 : ℝ) < 3))
  have htail : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (∫ t in c..1, slopeLength n t) / Real.log n < ε / (2 * M) := by
    have h := Metric.tendsto_nhds.1 (he c hc0 hc1) (ε / (2 * M)) (by positivity)
    filter_upwards [h] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans_lt hn
  filter_upwards [hmass, htail] with n hmass_n htail_n
  simp only [Real.dist_eq, sub_zero]
  have hfactor : 0 ≤ (n : ℝ) / Real.log n :=
    div_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)
  have hcg : ContinuousOn (fun t => slopeLength n t * g t) (Icc (1 / 2 : ℝ) 1) :=
    (hc n).continuousOn.mul hg
  have hsplit : band n g =
      (∫ t in (1 / 2 : ℝ)..c, slopeLength n t * g t) +
      (∫ t in c..1, slopeLength n t * g t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_subinterval hcg le_rfl hc0.le hc1.le)
      (intervalIntegrable_on_subinterval hcg hc0.le hc1.le le_rfl)).symm
  have hpartial : (∫ t in (1 / 2 : ℝ)..c, slopeLength n t) ≤ band n (fun _ => 1) := by
    simp only [band, mul_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hc n).intervalIntegrable (1 / 2) c) ((hc n).intervalIntegrable c 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hc1.le (hp n))
  have hbound : |band n g| ≤ (ε / 6) * band n (fun _ => 1) +
      M * ∫ t in c..1, slopeLength n t := by
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_integral_slope_mul_le (hc n) (hp n) hg le_rfl hc0.le hc1.le hsmall).trans
        (mul_le_mul_of_nonneg_left hpartial (by positivity))
    · exact abs_integral_slope_mul_le (hc n) (hp n) hg hc0.le hc1.le le_rfl
        (fun t ht => hM t ⟨hc0.le.trans ht.1, ht.2⟩)
  calc
    |(n : ℝ) * band n g / Real.log n| = ((n : ℝ) / Real.log n) * |band n g| := by
      rw [show (n : ℝ) * band n g / Real.log n =
        ((n : ℝ) / Real.log n) * band n g by ring, abs_mul, abs_of_nonneg hfactor]
    _ ≤ ((n : ℝ) / Real.log n) *
        ((ε / 6) * band n (fun _ => 1) + M * ∫ t in c..1, slopeLength n t) :=
      mul_le_mul_of_nonneg_left hbound hfactor
    _ = (ε / 6) * ((n : ℝ) * band n (fun _ => 1) / Real.log n) +
        M * ((n : ℝ) * (∫ t in c..1, slopeLength n t) / Real.log n) := by ring
    _ < (ε / 6) * 3 + M * (ε / (2 * M)) :=
      add_lt_add (mul_lt_mul_of_pos_left hmass_n (by positivity))
        (mul_lt_mul_of_pos_left htail_n hMpos)
    _ = ε := by field_simp [hMpos.ne']; ring

theorem concentration_of_mass_and_tails
    (hc : ∀ n, Continuous (slopeLength n))
    (hp : ∀ n t, 0 < slopeLength n t)
    (hm : Tendsto (fun n : ℕ => (n : ℝ) * band n (fun _ => 1) / Real.log n)
      atTop (𝓝 (9 / 4)))
    (he : ∀ c : ℝ, 1 / 2 < c → c < 1 →
      Tendsto (fun n : ℕ => (n : ℝ) * (∫ t in c..1, slopeLength n t) / Real.log n)
        atTop (𝓝 0)) :
    Concentration := by
  intro f hf
  let g : ℝ → ℝ := fun t => f t - f (1 / 2)
  have hg : ContinuousOn g (Icc (1 / 2 : ℝ) 1) := hf.sub continuousOn_const
  have hg0 : g (1 / 2) = 0 := sub_self _
  have hzero := tendsto_band_zero_of_zero_left hc (fun n t => (hp n t).le) hm he hg hg0
  have hsum : Tendsto
      (fun n : ℕ => (n : ℝ) * band n g / Real.log n +
        ((n : ℝ) * band n (fun _ => 1) / Real.log n) * f (1 / 2))
      atTop (𝓝 (9 / 4 * f (1 / 2))) := by
    simpa only [zero_add] using hzero.add (hm.mul tendsto_const_nhds)
  convert hsum using 1
  funext n
  have hband : band n g = band n f - band n (fun _ => 1) * f (1 / 2) := by
    simp only [band, g, mul_one, mul_sub]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const]
    · exact intervalIntegrable_on_subinterval ((hc n).continuousOn.mul hf)
        le_rfl (by norm_num) le_rfl
    · exact ((hc n).mul continuous_const).intervalIntegrable _ _
  rw [hband]
  ring

end Favard
