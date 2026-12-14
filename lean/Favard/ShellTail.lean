import Favard.Shell

/-! The excess over a fixed truncation level is negligible after division
by log n. The exterior estimate controls each fixed shell, and the upper
bound provides a summable geometric majorant for the excess. -/

noncomputable section
open Filter Topology
namespace Favard

private lemma tail_log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

private lemma tail_radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius
  positivity

private lemma tail_fixed_shell (he : exteriorVanishing)
    (hc : ∀ n, Continuous (slopeLength n)) (hp : ∀ n t, 0 < slopeLength n t)
    (k : ℕ) : Tendsto (fun n : ℕ => shell n k / Real.log n) atTop (𝓝 0) := by
  have hk : radius k ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have hs : radius (k + 1) = radius k * (1/2) := by
    unfold radius
    rw [pow_succ _ (k + 1)]
  have hstep : 1/2 + radius (k + 1) ≤ 1/2 + radius k := by
    linarith [tail_radius_pos k]
  have hend : 1/2 + radius k ≤ 1 := by linarith
  have hleft : 1/2 < 1/2 + radius (k + 1) := lt_add_of_pos_right _ (tail_radius_pos _)
  have hright : 1/2 + radius (k + 1) < 1 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (he _ hleft hright) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (intervalIntegral.integral_nonneg_of_forall hstep (fun t => (hp n t).le)))
      (tail_log_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    apply div_le_div_of_nonneg_right _ (tail_log_pos hn).le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact intervalIntegral.integral_mono_interval le_rfl hstep hend
      (Eventually.of_forall fun t => (hp n t).le) ((hc n).intervalIntegrable _ _)

theorem shell_tail (hu : shellUpper) (he : exteriorVanishing)
    (hc : ∀ n, Continuous (slopeLength n)) (hp : ∀ n t, 0 < slopeLength n t) :
    ∃ B : ℝ, 9/4 * Real.log 2 ≤ B ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (Nat.log 2 n),
        (shell n k - min (shell n k) B)) / Real.log n) atTop (𝓝 0) := by
  obtain ⟨C, hC, hupper⟩ := hu
  let B := max C (9/4 * Real.log 2)
  have hCB : C ≤ B := le_max_left _ _
  refine ⟨B, le_max_right _ _, ?_⟩
  let f (n k : ℕ) : ℝ := if k < Nat.log 2 n then
    (shell n k - min (shell n k) B) / Real.log n else 0
  have hnonneg (n k : ℕ) (hn : 2 ≤ n) : 0 ≤ f n k := by
    unfold f
    split
    · exact div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (tail_log_pos hn).le
    · exact le_rfl
  have hfixed (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 0) := by
    have hlim := tail_fixed_shell he hc hp k
    have hlim' : Tendsto (fun n : ℕ => max (shell n k / Real.log n) 0) atTop (𝓝 0) := by
      simpa using hlim.max (tendsto_const_nhds (x := (0 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn using hnonneg n k hn
    · filter_upwards [eventually_ge_atTop 2] with n hn
      unfold f
      split
      · rcases le_total (shell n k) B with h | h
        · rw [min_eq_left h, sub_self, zero_div]
          exact le_max_right _ _
        · rw [min_eq_right h]
          exact (div_le_div_of_nonneg_right (sub_le_self _ (hC.le.trans hCB))
            (tail_log_pos hn).le).trans (le_max_left _ _)
      · exact le_max_right _ _
  have hsum : Summable (fun k => C * radius k) := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ k, ‖f n k‖ ≤ C * radius k := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg n k hn)]
    have hpos := mul_nonneg hC.le (tail_radius_pos k).le
    unfold f
    split
    · rcases le_total (shell n k) B with h | h
      · rw [min_eq_left h, sub_self, zero_div]
        exact hpos
      · rw [min_eq_right h, div_le_iff₀ (tail_log_pos hn)]
        linarith [hupper n hn k]
    · exact hpos
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : ℝ))
    hsum hfixed hbound
  rw [tsum_zero] at hlim
  apply hlim.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (Nat.log 2 n)), Finset.sum_div]
  · refine Finset.sum_congr rfl ?_
    intro k hk
    simp only [f, ite_eq_left (Finset.mem_range.mp hk)]
  · intro k hk
    simp only [f, ite_eq_right (mt Finset.mem_range.mpr hk)]

end Favard
