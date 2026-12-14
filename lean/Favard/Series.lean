import Favard.Basic

/-! The explicit coefficient series and its truncation error. -/

open scoped BigOperators

namespace Favard

theorem coeffTerm_pos (l : ℕ) : 0 < coeffTerm l := by
  unfold coeffTerm weight
  positivity

theorem coeffTerm_le_geometric (l : ℕ) : coeffTerm l ≤ (1 / 8 : ℝ) ^ l := by
  unfold coeffTerm weight
  apply mul_le_of_le_one_right (by positivity)
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · norm_num

theorem summable_coeffTerm : Summable coeffTerm :=
  Summable.of_nonneg_of_le (fun l => (coeffTerm_pos l).le) coeffTerm_le_geometric
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient
  exact mul_pos (div_pos (by norm_num) Real.pi_pos)
    (summable_coeffTerm.tsum_pos (fun l => (coeffTerm_pos l).le) 0 (coeffTerm_pos 0))

/-- A summand in the paper is written with a positive real exponent in the denominator. -/
theorem coeffTerm_eq_paper_term (l : ℕ) :
    coeffTerm l = (1 / 8 : ℝ) ^ l / (1 + (1 / 16 : ℝ) ^ l / 4) ^ ((3 : ℝ) / 2) := by
  have hsquare : (((1 / 4 : ℝ) ^ l / 2) ^ 2) = (1 / 16 : ℝ) ^ l / 4 := by
    rw [div_pow, ← pow_mul, Nat.mul_comm l 2, pow_mul]
    norm_num
  unfold coeffTerm weight
  rw [hsquare, neg_div, Real.rpow_neg (by positivity)]
  simp only [div_eq_mul_inv]

theorem coefficient_eq_paper_series :
    coefficient = 18 / Real.pi *
      ∑' l : ℕ, (1 / 8 : ℝ) ^ l / (1 + (1 / 16 : ℝ) ^ l / 4) ^ ((3 : ℝ) / 2) := by
  simp only [coefficient, coeffTerm_eq_paper_term]

/-- The error in the unscaled series after taking the terms indexed below `N`. -/
theorem coeffTerm_tail_bound (N : ℕ) :
    0 ≤ (∑' l : ℕ, coeffTerm l) - (∑ l ∈ Finset.range N, coeffTerm l) ∧
    (∑' l : ℕ, coeffTerm l) - (∑ l ∈ Finset.range N, coeffTerm l) ≤
      (8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N := by
  rw [← summable_coeffTerm.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine ⟨tsum_nonneg fun l => (coeffTerm_pos (l + N)).le, ?_⟩
  have htail : Summable (fun l : ℕ => coeffTerm (l + N)) :=
    (summable_nat_add_iff N).2 summable_coeffTerm
  have hgeom : Summable (fun l : ℕ => (1 / 8 : ℝ) ^ (l + N)) :=
    (summable_nat_add_iff N).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  calc
    (∑' l : ℕ, coeffTerm (l + N)) ≤ ∑' l : ℕ, (1 / 8 : ℝ) ^ (l + N) :=
      htail.tsum_le_tsum (fun l => coeffTerm_le_geometric (l + N)) hgeom
    _ = (8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N := by
      simp only [pow_add, tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

/-- The error in the coefficient after taking the terms indexed below `N`. -/
theorem coefficient_tail_error (N : ℕ) :
    0 ≤ coefficient - (18 / Real.pi) * (∑ l ∈ Finset.range N, coeffTerm l) ∧
    coefficient - (18 / Real.pi) * (∑ l ∈ Finset.range N, coeffTerm l) ≤
      (18 / Real.pi) * ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N) := by
  have hscale : 0 ≤ (18 / Real.pi) := div_nonneg (by norm_num) Real.pi_pos.le
  unfold coefficient
  rw [← mul_sub]
  exact ⟨mul_nonneg hscale (coeffTerm_tail_bound N).1,
    mul_le_mul_of_nonneg_left (coeffTerm_tail_bound N).2 hscale⟩

end Favard
