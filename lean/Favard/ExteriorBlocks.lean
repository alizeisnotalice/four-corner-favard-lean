import Favard.TerminalStops

/-! Successive disjoint address blocks in the finite normalized projection. -/

noncomputable section
open Set MeasureTheory Filter
namespace Favard

/-- The endpoint cell of a labeled prefix, with half-open grid convention. -/
def endpointBin (m : ℕ) (t : ℝ) (i : ℕ) := gridIndex m (prefixStart m i t)

def endpointWords (m : ℕ) (t : ℝ) (k : ℕ) :=
  (Finset.range (4^m)).filter fun i => endpointBin m t i = k

def occupiedBins (m : ℕ) (t : ℝ) := (Finset.range (4^m)).image (endpointBin m t)

def heavyBins (m : ℕ) (t T : ℝ) :=
  (occupiedBins m t).filter fun k => T ≤ ((endpointWords m t k).card : ℝ)

def successWords (m : ℕ) (t T : ℝ) :=
  (Finset.range (4^m)).filter fun i => endpointBin m t i ∈ heavyBins m t T

def blockSuccess (m : ℕ) (t T : ℝ) : ℝ := (successWords m t T).card / (4:ℝ)^m

theorem blockSuccess_mem (m : ℕ) (t T : ℝ) : blockSuccess m t T ∈ Icc (0:ℝ) 1 := by
  constructor
  · unfold blockSuccess; positivity
  · rw [blockSuccess, div_le_one (by positivity)]
    exact_mod_cast (Finset.card_filter_le (Finset.range (4^m)) _).trans_eq (Finset.card_range _)

private def extCopy (m s i : ℕ) (t : ℝ) := {x | 0 < Z s t ((4:ℝ)^m*(x-prefixStart m i t))}

private theorem extCopy_subset (m s i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    extCopy m s i t ⊆ wordHull m i t := by
  intro x hx
  have h := Z_pos_subset s ht hx
  have hp : 0 < (4:ℝ)^m := by positivity
  have hl := (mul_nonneg_iff_of_pos_left hp).mp h.1
  have hh := (le_div_iff₀' hp).mpr h.2
  rw [one_div] at hh
  exact ⟨sub_nonneg.mp hl, by linarith only [hh]⟩

private theorem extCopy_length (m s i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (extCopy m s i t) = ((4:ℝ)^m)⁻¹ * hit t s := by
  have he : extCopy m s i t = (fun x : ℝ => -prefixStart m i t + x) ⁻¹'
      ((fun y : ℝ => 4^m * y) ⁻¹' {z | 0 < Z s t z}) := by
    ext x; simp [extCopy, sub_eq_add_neg, add_comm]
  rw [he, Measure.real, measure_preimage_add, Real.volume_preimage_mul_left (by positivity),
    ENNReal.toReal_mul, abs_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
  exact congrArg (fun z => ((4:ℝ)^m)⁻¹ * z) (volume_Z_pos s ht)

def doubleBin (m k : ℕ) := Icc ((k:ℝ)*gridWidth m) (((k:ℝ)+2)*gridWidth m)

theorem wordHull_subset_doubleBin (m i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    wordHull m i t ⊆ doubleBin m (endpointBin m t i) := by
  intro x hx
  obtain ⟨hl,hu⟩ := gridIndex_bounds m (prefixStart_nonneg m i ht)
  refine ⟨hl.trans hx.1, ?_⟩
  change x ≤ ((gridIndex m (prefixStart m i t) : ℝ)+2)*gridWidth m
  have h : x ≤ prefixStart m i t + gridWidth m := hx.2
  linarith only [h,hu]

private theorem doubleBin_length (m k : ℕ) : volume.real (doubleBin m k) = 2*gridWidth m := by
  rw [doubleBin,Real.volume_real_Icc_of_le (by nlinarith only [gridWidth_pos m])]
  ring

private theorem heavyBin_count (m : ℕ) (t T : ℝ) :
    (heavyBins m t T).card * T ≤ ((successWords m t T).card : ℝ) := by
  have hh : (∑ k ∈ heavyBins m t T, (endpointWords m t k).card) = (successWords m t T).card :=
    Finset.sum_card_fiberwise_eq_card_filter ..
  rw [← hh, Nat.cast_sum]
  calc
    _ = ∑ _k ∈ heavyBins m t T, T := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ hk => (Finset.mem_filter.mp hk).2

/-- One successful block costs at most two cells per occupied heavy bin.
All unsuccessful prefixes are affine copies of the actual remaining support. -/
theorem hit_block_step (m s : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    hit t (s+m) ≤ 2/T * blockSuccess m t T + (1-blockSuccess m t T)*hit t s := by
  classical
  let H := heavyBins m t T
  let F := (Finset.range (4^m)) \ successWords m t T
  let U := ⋃ k ∈ H, doubleBin m k
  let S := ⋃ i ∈ F, extCopy m s i t
  have hu : volume U ≠ ⊤ := measure_biUnion_ne_top H.finite_toSet fun _ _ => measure_Icc_lt_top.ne
  have hs : volume S ≠ ⊤ := measure_biUnion_ne_top F.finite_toSet fun i _ =>
    measure_ne_top_of_subset (extCopy_subset m s i ht) measure_Icc_lt_top.ne
  have hcover : {x | 0 < Z (s+m) t x} ⊆ U ∪ S := by
    intro x hx
    change 0 < Z (s+m) t x at hx
    rw [Z_prefix_expansion,copySum] at hx
    obtain ⟨i, hi, hxi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Z_nonneg _ _ _)).mp hx
    by_cases hg : endpointBin m t i ∈ H
    · exact Or.inl (mem_iUnion₂.mpr ⟨_, hg, wordHull_subset_doubleBin m i ht (extCopy_subset m s i ht hxi)⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,fun hi => hg (Finset.mem_filter.mp hi).2⟩,hxi⟩)
  have hU : volume.real U ≤ 2/T * blockSuccess m t T := by
    calc
      _ ≤ ∑ k ∈ H, volume.real (doubleBin m k) := measureReal_biUnion_finset_le _ _
      _ = 2 * ((H.card : ℝ) / (4:ℝ)^m) := by
        simp only [doubleBin_length,Finset.sum_const,nsmul_eq_mul,gridWidth]; ring
      _ ≤ _ := by
        have hp : 0 < (4:ℝ)^m := by positivity
        dsimp [H,blockSuccess]
        field_simp
        linarith only [heavyBin_count m t T]
  have hF : (F.card : ℝ) = (4:ℝ)^m - (successWords m t T).card := by
    have hsub : successWords m t T ⊆ Finset.range (4^m) := Finset.filter_subset _ _
    dsimp [F]
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), Finset.card_range]
    norm_cast
  have hS : volume.real S ≤ (1-blockSuccess m t T)*hit t s := by
    calc
      _ ≤ ∑ i ∈ F, volume.real (extCopy m s i t) := measureReal_biUnion_finset_le _ _
      _ = _ := by
        simp only [extCopy_length _ _ _ ht, Finset.sum_const,nsmul_eq_mul,hF,blockSuccess]
        field_simp
  calc
    _ = volume.real {x | 0 < Z (s+m) t x} := (volume_Z_pos _ ht).symm
    _ ≤ volume.real (U ∪ S) := measureReal_mono hcover (measure_union_ne_top hu hs)
    _ ≤ volume.real U + volume.real S := measureReal_union_le _ _
    _ ≤ _ := add_le_add hU hS

/-- For every number of disjoint blocks, including when no bin succeeds. -/
theorem hit_disjoint_blocks (m L s : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    hit t (s+L*m) ≤ 2/T + (1-blockSuccess m t T)^L * hit t s := by
  have hp := (blockSuccess_mem m t T).2
  induction L with
  | zero => simp; positivity
  | succ L ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine (hit_block_step m _ ht hT).trans ?_
    calc
      _ ≤ 2/T*blockSuccess m t T + (1-blockSuccess m t T)*
          (2/T+(1-blockSuccess m t T)^L*hit t s) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp))
      _ = _ := by rw [pow_succ]; ring

end Favard
