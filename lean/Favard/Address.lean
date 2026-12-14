import Favard.Tiles

/-! Index the four copies by their order at slope 1/2. The quotient by the
previous block size gives the new leading digit, and the remainder retains
the whole previous address. -/
noncomputable section
open Set
namespace Favard

private def digitCoeff (j : ℕ) : ℝ :=
  if j = 1 then 2 else if j = 2 then -2 else 0

private def digitShift (j : ℕ) (t : ℝ) : ℝ :=
  (j : ℝ) + digitCoeff j * tilt t

private def extendCoeff (M : ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  (d (k % M) + digitCoeff (k / M)) / 4

private theorem digitShift_nonneg {j : ℕ} (hj : j < 4) {t : ℝ}
    (ht : 1/2 ≤ t) (ht' : t ≤ 1) : 0 ≤ digitShift j t := by
  have hp : 0 < 1 + t := by linarith
  have hl : 0 ≤ tilt t := div_nonneg (by linarith) hp.le
  have hu : tilt t ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  interval_cases j <;> norm_num [digitShift, digitCoeff] <;> linarith

private theorem start_block {M i : ℕ} (hi : i < M) (d : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    tileStart (M * 4) (i + M*j) (extendCoeff M d (i + M*j)) t =
      (tileStart M i (d i) t + digitShift j t) / 4 := by
  have hM : 0 < M := Nat.zero_lt_of_lt hi
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  unfold tileStart extendCoeff digitShift
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hM,
    Nat.div_eq_of_lt hi, zero_add]
  push_cast
  field_simp
  ring

private theorem tile_block {M i : ℕ} (hi : i < M) (d : ℕ → ℝ) (j : ℕ) (t x : ℝ) :
    tile (M * 4) (i + M*j) (extendCoeff M d (i + M*j)) t x =
      tile M i (d i) t (4*x - digitShift j t) := by
  have hw : 1 / ((↑(M * 4 : ℕ)) : ℝ) = (1 / (M : ℝ)) / 4 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_div_div]
  unfold tile
  rw [start_block hi, hw]
  have hm (a b c : ℝ) : x ∈ Icc ((a + b)/4) ((a + b)/4 + c/4) ↔
      4*x - b ∈ Icc a (a + c) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [Set.indicator, hm]

private theorem sum_blocks (M k : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (M*k), f a =
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range M, f (i + M*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Nat.add_comm (M*k)]

/-- Each projected address has one affine displacement, independent of the
slope. Closed endpoints contribute with their full multiplicities. -/
theorem exists_tiles (n : ℕ) : ∃ d : ℕ → ℝ, HasTiles n d := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp [HasTiles, tileStart, tile, Z]⟩
  | succ n ih =>
    obtain ⟨d, hd, hs, hz⟩ := ih
    let M := 4^n
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨extendCoeff M d, ?_, ?_, ?_⟩
    · intro k _
      have hb := abs_le.mp (hd (k % M) (Nat.mod_lt _ hM))
      unfold extendCoeff digitCoeff
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · intro k hk t ht ht'
      rw [pow_succ] at hk ⊢
      have hj : k / M < 4 := (Nat.div_lt_iff_lt_mul hM).mpr (by rw [Nat.mul_comm]; exact hk)
      have h := start_block (Nat.mod_lt k hM) d (k / M) t
      rw [Nat.mod_add_div] at h
      rw [h]
      exact div_nonneg (add_nonneg (hs _ (Nat.mod_lt k hM) t ht ht')
        (digitShift_nonneg hj ht ht')) (by norm_num)
    · intro t ht ht' x
      have hp : 0 < 1 + t := by linarith
      have h1 : normShift t = 1 + 2 * tilt t := by
        unfold normShift tilt
        field_simp
        ring
      have h2 : 3 - normShift t = 2 + -2 * tilt t := by rw [h1]; ring
      have hblock (j : ℕ) :
          (∑ i ∈ Finset.range M, tile (M * 4) (i + M*j)
            (extendCoeff M d (i + M*j)) t x) = Z n t (4*x - digitShift j t) := by
        rw [hz t ht ht']
        exact Finset.sum_congr rfl fun i hi => tile_block (Finset.mem_range.mp hi) d j t x
      rw [pow_succ, sum_blocks]
      change Z (n+1) t x = ∑ j ∈ Finset.range 4, ∑ i ∈ Finset.range M,
        tile (M * 4) (i + M*j) (extendCoeff M d (i + M*j)) t x
      simp_rw [hblock]
      rw [Z_succ, h2, h1]
      norm_num [Finset.sum_range_succ, digitShift, digitCoeff]

end Favard
