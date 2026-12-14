import Favard.Basic

open scoped BigOperators

namespace Favard

/-- Bounding the support in each coordinate gives a uniform bound on the pair sum. -/
theorem pair_sum_bound {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 < a)
    (f : ℕ → ℕ → ℝ)
    (hb : ∀ i < M, ∀ j < M, f i j ≤ 16 * (min a (1 / (M : ℝ))) ^ 2)
    (hz : ∀ i < M, ∀ j < M, 6 * a * M < (i : ℝ) ∨ 6 * a * M < (j : ℝ) →
      f i j = 0) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f i j) ≤ 784 * a ^ 2 := by
  classical
  let cutoff : ℝ := 6 * a * M
  let scale : ℝ := min a (1 / (M : ℝ))
  let indices : Finset ℕ := (Finset.range M).filter fun (i : ℕ) => (i : ℝ) ≤ cutoff
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hcutoff : 0 ≤ cutoff := by dsimp [cutoff]; positivity
  have hscale : 0 ≤ scale := le_min ha.le (by positivity)
  have hsub : indices ⊆ Finset.range M := Finset.filter_subset _ _
  have houtside {i : ℕ} (hi : i ∈ Finset.range M) (hi' : i ∉ indices) :
      cutoff < (i : ℝ) := by
    apply lt_of_not_ge
    intro hin
    exact hi' (Finset.mem_filter.mpr ⟨hi, hin⟩)
  have hcard : (indices.card : ℝ) ≤ cutoff + 1 := by
    have hsubFloor : indices ⊆ Finset.range (⌊cutoff⌋₊ + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_floor_iff hcutoff).mpr (Finset.mem_filter.mp hi).2))
    have hcardFloor : indices.card ≤ ⌊cutoff⌋₊ + 1 := by
      simpa only [Finset.card_range] using Finset.card_le_card hsubFloor
    calc
      (indices.card : ℝ) ≤ (⌊cutoff⌋₊ : ℝ) + 1 := by exact_mod_cast hcardFloor
      _ ≤ cutoff + 1 := add_le_add (Nat.floor_le hcutoff) le_rfl
  have hscaled_card : (indices.card : ℝ) * scale ≤ 7 * a := by
    have hscaleM : scale * (M : ℝ) ≤ 1 :=
      (le_div_iff₀ hMreal).mp (min_le_right a (1 / (M : ℝ)))
    calc
      (indices.card : ℝ) * scale ≤ (cutoff + 1) * scale :=
        mul_le_mul_of_nonneg_right hcard hscale
      _ = (6 * a) * (scale * M) + scale := by dsimp [cutoff]; ring
      _ ≤ (6 * a) * 1 + a :=
        add_le_add (mul_le_mul_of_nonneg_left hscaleM (by positivity))
          (min_le_left a (1 / (M : ℝ)))
      _ = 7 * a := by ring
  calc
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f i j) =
        ∑ i ∈ indices, ∑ j ∈ Finset.range M, f i j := by
      symm
      apply Finset.sum_subset hsub
      intro i hi hi'
      exact Finset.sum_eq_zero fun j hj =>
        hz i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
          (Or.inl (houtside hi hi'))
    _ = ∑ i ∈ indices, ∑ j ∈ indices, f i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      symm
      apply Finset.sum_subset hsub
      intro j hj hj'
      exact hz i (Finset.mem_range.mp (hsub hi)) j (Finset.mem_range.mp hj)
        (Or.inr (houtside hj hj'))
    _ ≤ ∑ _i ∈ indices, ∑ _j ∈ indices, 16 * scale ^ 2 := by
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hb i (Finset.mem_range.mp (hsub hi)) j (Finset.mem_range.mp (hsub hj))
    _ = 16 * ((indices.card : ℝ) * scale) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 16 * (7 * a) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hscale) hscaled_card 2)
        (by norm_num)
    _ = 784 * a ^ 2 := by ring

end Favard
