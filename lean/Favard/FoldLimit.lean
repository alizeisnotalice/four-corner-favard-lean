import Favard.Basic

/-!
The last summation in the coefficient argument. The geometric decomposition,
the estimates on the basic band, and the individual band limits are hypotheses.
-/

noncomputable section
open Filter Topology
namespace Favard

private theorem eventually_log_nat_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)

/-- A geometric remainder is negligible even after multiplication by n / log n. -/
theorem tendsto_normalized_fold_remainder (r : ℕ → ℝ) {C : ℝ}
    (hr : ∀ᶠ n in atTop, |r n| ≤ C * (1 / 4 : ℝ) ^ n) :
    Tendsto (fun n : ℕ => (n : ℝ) * r n / Real.log n) atTop (𝓝 0) := by
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one
      (r := (1 / 4 : ℝ)) (by norm_num)).summable.mul_left C
  refine squeeze_zero_norm' ?_ hs.tendsto_atTop_zero
  filter_upwards [hr, eventually_log_nat_ge_one] with n hn hlog
  have hl : 0 ≤ Real.log n := zero_le_one.trans hlog
  rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg hl]
  calc
    _ ≤ (n : ℝ) * |r n| := div_le_self (by positivity) hlog
    _ ≤ n * (C * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- The uniform estimate on the first half of the bands suffices. On the
second half the crude estimate costs at most a factor of 2l after normalization. -/
theorem tendsto_normalized_fold_sum (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hfixed : ∀ l : ℕ, Tendsto (fun n : ℕ => (n : ℝ) * a n l / Real.log n)
      atTop (𝓝 (b l)))
    (hhull : ∀ᶠ n in atTop, ∀ l < n, |a n l| ≤ C)
    (hsmall : ∀ᶠ n in atTop, ∀ l ≤ n / 2, |a n l| ≤ C * Real.log n / n) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (∑ l ∈ Finset.range n, (1 / 8 : ℝ) ^ l * a n l) / Real.log n)
      atTop (𝓝 (∑' l : ℕ, (1 / 8 : ℝ) ^ l * b l)) := by
  let f (n l : ℕ) := if l < n then (1 / 8 : ℝ) ^ l * (n * a n l / Real.log n) else 0
  have hsum : Summable (fun l : ℕ => (1 / 8 : ℝ) ^ l * (C + 2 * C * l)) := by
    have h₁ := (summable_geometric_of_lt_one (r := (1 / 8 : ℝ))
      (by norm_num) (by norm_num)).mul_left C
    have h₂ := (hasSum_coe_mul_geometric_of_norm_lt_one
      (r := (1 / 8 : ℝ)) (by norm_num)).summable.mul_left (2 * C)
    refine (h₁.add h₂).congr ?_
    intro l
    ring
  have hpt (l : ℕ) : Tendsto (fun n => f n l) atTop (𝓝 ((1 / 8 : ℝ) ^ l * b l)) := by
    refine ((hfixed l).const_mul ((1 / 8 : ℝ) ^ l)).congr' ?_
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [f, hn]
  have hdom : ∀ᶠ n in atTop, ∀ l : ℕ, ‖f n l‖ ≤ (1 / 8 : ℝ) ^ l * (C + 2 * C * l) := by
    filter_upwards [hhull, hsmall, eventually_log_nat_ge_one, eventually_gt_atTop 0]
      with n hbig hlo hlog hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hl : 0 < Real.log n := zero_lt_one.trans_le hlog
    intro l
    by_cases hln : l < n
    · rw [show f n l = _ from ite_eq_left hln, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ (1 / 8 : ℝ) ^ l by positivity), abs_div,
        abs_mul, Nat.abs_cast, abs_of_pos hl]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hhalf : l ≤ n / 2
      · calc
          _ ≤ (n : ℝ) * (C * Real.log n / n) / Real.log n := by
            gcongr
            exact hlo l hhalf
          _ = C := by field_simp
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · have hnl : (n : ℝ) ≤ 2 * l := by exact_mod_cast (show n ≤ 2 * l by omega)
        calc
          _ ≤ (n : ℝ) * |a n l| := div_le_self (by positivity) hlog
          _ ≤ (2 * l : ℝ) * C := mul_le_mul hnl (hbig l hln) (abs_nonneg _) (by positivity)
          _ = 2 * C * l := by ring
          _ ≤ _ := le_add_of_nonneg_left hC
    · simp only [f, ite_eq_right hln, norm_zero]
      positivity
  refine (tendsto_tsum_of_dominated_convergence (f := f)
    (g := fun l => (1 / 8 : ℝ) ^ l * b l) hsum hpt hdom).congr' ?_
  filter_upwards with n
  rw [tsum_eq_sum (s := Finset.range n) (by
    intro l hl
    simp [f, Finset.mem_range.mpr.mt hl]), Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro l hl
  rw [show f n l = _ from ite_eq_left (Finset.mem_range.mp hl)]
  ring

/-- Transfer the limits of the two basic-band contributions, including their
weights at 1/2, to the orthogonal Favard coefficient. Here r already includes
the angular prefactor 4/π. -/
theorem limitStatement_of_folds (a : ℕ → ℕ → ℝ) (r : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hfold : ∀ᶠ n in atTop, favardLength n =
      4 / Real.pi * (∑ l ∈ Finset.range n, (1 / 8 : ℝ) ^ l * a n l) + r n)
    (hr : ∀ᶠ n in atTop, |r n| ≤ C * (1 / 4 : ℝ) ^ n)
    (hfixed : ∀ l : ℕ, Tendsto (fun n : ℕ => (n : ℝ) * a n l / Real.log n)
      atTop (𝓝 (9 / 2 * weight ((1 / 4 : ℝ) ^ l / 2))))
    (hhull : ∀ᶠ n in atTop, ∀ l < n, |a n l| ≤ C)
    (hsmall : ∀ᶠ n in atTop, ∀ l ≤ n / 2, |a n l| ≤ C * Real.log n / n) :
    LimitStatement := by
  have hsum := tendsto_normalized_fold_sum a
    (fun l => 9 / 2 * weight ((1 / 4 : ℝ) ^ l / 2)) hC hfixed hhull hsmall
  have hlim := (hsum.const_mul (4 / Real.pi)).add (tendsto_normalized_fold_remainder r hr)
  have heq : (∑' l : ℕ, (1 / 8 : ℝ) ^ l * (9 / 2 * weight ((1 / 4 : ℝ) ^ l / 2))) =
      9 / 2 * ∑' l : ℕ, coeffTerm l := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro l
    unfold coeffTerm
    ring
  rw [heq, add_zero, ← mul_assoc, show (4 : ℝ) / Real.pi * (9 / 2) = 18 / Real.pi by ring] at hlim
  unfold LimitStatement coefficient
  refine hlim.congr' ?_
  filter_upwards [hfold] with n hn
  rw [hn]
  ring

end Favard
