import Favard.StoppedCover

/-! The terminal weighted energy of the actual stopping cutoff. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def gridWidth (n : ℕ) : ℝ := ((4:ℝ)^n)⁻¹
def gridIndex (n : ℕ) (x : ℝ) : ℕ := ⌊x / gridWidth n⌋₊
def closedGrid (n k : ℕ) : Set ℝ :=
  Icc ((k:ℝ)*gridWidth n) (((k:ℝ)+1)*gridWidth n)

theorem gridWidth_pos (n : ℕ) : 0 < gridWidth n := by unfold gridWidth; positivity

theorem gridIndex_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((gridIndex n x : ℕ):ℝ)*gridWidth n ≤ x ∧
    x < (((gridIndex n x : ℕ):ℝ)+1)*gridWidth n :=
  ⟨(le_div_iff₀ (gridWidth_pos n)).mp (Nat.floor_le (div_nonneg hx (gridWidth_pos n).le)),
    (div_lt_iff₀ (gridWidth_pos n)).mp (Nat.lt_floor_add_one _)⟩

theorem gridIndex_mem (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ closedGrid n (gridIndex n x) :=
  ⟨(gridIndex_bounds n hx).1, (gridIndex_bounds n hx).2.le⟩

theorem prefixStart_nonneg (n i : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ prefixStart n i t := by
  have h1 : 0 < 1+t := by linarith
  have ha : 0 ≤ normShift t := div_nonneg (by linarith) h1.le
  have hb : normShift t ≤ 3 := (div_le_iff₀ h1).mpr (by linarith)
  induction n generalizing i with
  | zero => simp [prefixStart]
  | succ n ih =>
    have h := ih (i%4^n)
    unfold prefixStart prefixShift
    split_ifs <;> linarith

private theorem gridIndex_word (n i : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ wordHull n i t) :
    gridIndex n x = gridIndex n (prefixStart n i t) ∨
      gridIndex n x = gridIndex n (prefixStart n i t)+1 := by
  let a := prefixStart n i t
  let w := gridWidth n
  have hw := gridWidth_pos n
  have ha := prefixStart_nonneg n i ht
  have hl : a ≤ x := hx.1
  have hh : x ≤ a+w := hx.2
  have h₁ := Nat.floor_mono (div_le_div_of_nonneg_right hl hw.le)
  have h₂ := Nat.floor_mono (div_le_div_of_nonneg_right hh hw.le)
  rw [add_div, div_self hw.ne', Nat.floor_add_one (div_nonneg ha hw.le)] at h₂
  change ⌊x/w⌋₊ = ⌊a/w⌋₊ ∨ ⌊x/w⌋₊ = ⌊a/w⌋₊+1
  change ⌊a/w⌋₊ ≤ ⌊x/w⌋₊ at h₁
  change ⌊x/w⌋₊ ≤ ⌊a/w⌋₊+1 at h₂
  omega

theorem closedGrid_measurable (n k : ℕ) : MeasurableSet (closedGrid n k) := measurableSet_Icc

/-- The closed and half-open conventions have the same projected mass. -/
theorem closedGrid_mass (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (projectionLaw t).real (closedGrid n k) = (projectionLaw t).real (gridInterval (n,k)) := by
  let := projectionLaw_nullSingletonClass ht
  have h : closedGrid n k = Icc (cellLeft (n,k)) (cellLeft (n,k) + cellWidth (n,k)) := by
    unfold closedGrid cellLeft cellWidth gridWidth; congr 1; ring
  rw [h]
  exact measureReal_congr Ico_ae_eq_Icc.symm

/-- The same mass estimate applies to a grid cell outside the unit hull,
whose projected mass vanishes including the endpoint 1. -/
theorem closedGrid_mass_bound_of_active {n k : ℕ} {t V x z : ℝ} (ht : 0 ≤ t)
    (hV : 0 ≤ V) (hg : 0 < stopCutoff (firstHeavy (projectionLaw t) V n) x)
    (hz : z ∈ closedGrid n k) (hd : |x-z| ≤ gridWidth n) :
    (projectionLaw t).real (closedGrid n k) ≤ V*gridWidth n := by
  by_cases hk : k < 4^n
  · rw [closedGrid_mass n k ht]
    apply le_of_not_gt
    apply not_cellHeavy_of_active hk hg _ hd
    exact ⟨hz.1, by simpa [cellLeft, cellWidth, gridWidth, add_mul] using hz.2⟩
  · have hL : 1 ≤ (k:ℝ)*gridWidth n := by
      have h' : (4:ℝ)^n ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
      simp only [gridWidth, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (4:ℝ)^n), one_mul]
      exact h'
    let := projectionLaw_nullSingletonClass ht
    have hnull : projectionLaw t (closedGrid n k) = 0 := by
      apply (measure_eq_zero_iff_ae_notMem).mpr
      filter_upwards [projectionLaw_ae_unit ht, (projectionLaw t).ae_ne 1] with y hy hne hc
      exact hne (le_antisymm hy.2 (hL.trans hc.1))
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact mul_nonneg hV (gridWidth_pos n).le

def terminalCells (n : ℕ) (t V : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (4^n)).filter fun k =>
    ∃ x ∈ closedGrid n k, 0 < stopCutoff (firstHeavy (projectionLaw t) V n) x

def terminalWords (n k : ℕ) (t : ℝ) : Finset ℕ :=
  ((Finset.range (4^n)).filter fun i => gridIndex n (prefixStart n i t) = k) ∪
    ((Finset.range (4^n)).filter fun i => gridIndex n (prefixStart n i t)+1 = k)

theorem terminalWords_subset (n k : ℕ) (t : ℝ) : terminalWords n k t ⊆ Finset.range (4^n) :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- One prefix contributes to at most two lists, uniformly in coincidences. -/
theorem terminalWords_total (n : ℕ) (t : ℝ) (cells : Finset ℕ) :
    (∑ k ∈ cells, (terminalWords n k t).card) ≤ 2 * 4^n := by
  let words := Finset.range (4^n)
  let b := fun i => gridIndex n (prefixStart n i t)
  calc
    _ ≤ ∑ k ∈ cells, ((words.filter fun i => b i = k).card +
        (words.filter fun i => b i+1 = k).card) :=
      Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _
    _ = (words.filter (fun i => b i ∈ cells)).card +
        (words.filter (fun i => b i+1 ∈ cells)).card := by
      rw [Finset.sum_add_distrib, Finset.sum_card_fiberwise_eq_card_filter,
        Finset.sum_card_fiberwise_eq_card_filter]
    _ ≤ words.card + words.card := Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    _ = _ := by simp [words, two_mul]

private theorem neighbor_witness {n k q : ℕ} {x : ℝ} (hx : x ∈ closedGrid n k)
    (h₁ : q ≤ k+1) (h₂ : k ≤ q+1) :
    ∃ z ∈ closedGrid n q, |x-z| ≤ gridWidth n := by
  have hw := gridWidth_pos n
  have hl := hx.1
  have hh := hx.2
  rcases lt_trichotomy q k with h | rfl | h
  · obtain rfl : k = q+1 := by omega
    refine ⟨((q:ℝ)+1)*gridWidth n, ⟨?_,le_rfl⟩, ?_⟩
    · nlinarith
    · simp only [Nat.cast_add, Nat.cast_one] at hl hh
      rw [abs_le]
      constructor <;> linarith
  · exact ⟨x,hx,by simpa using hw.le⟩
  · obtain rfl : q = k+1 := by omega
    refine ⟨((k:ℝ)+1)*gridWidth n, ⟨by simp, ?_⟩, ?_⟩
    · simp only [Nat.cast_add, Nat.cast_one]
      nlinarith
    · rw [abs_le]
      constructor <;> linarith

/-- All words assigned to an active cell lie in the union of the cell and
its two neighbors. Each of these has projected mass at most one cell budget. -/
theorem terminalWords_card {n k : ℕ} {t V : ℝ} (ht : 0 ≤ t) (hV : 0 ≤ V)
    (hk : k ∈ terminalCells n t V) : ((terminalWords n k t).card : ℝ) ≤ 3*V := by
  classical
  obtain ⟨_,x,hx,hactive⟩ := Finset.mem_filter.mp hk
  let neighbors : Finset ℕ := {k-1,k,k+1}
  let s := ⋃ q ∈ neighbors, closedGrid n q
  have hnm (q : ℕ) (hq : q ∈ neighbors) : (projectionLaw t).real (closedGrid n q) ≤ V*gridWidth n := by
    have : q = k-1 ∨ q = k ∨ q = k+1 := by simpa [neighbors] using hq
    obtain ⟨z,hz,hd⟩ := neighbor_witness (q := q) hx (by omega) (by omega)
    exact closedGrid_mass_bound_of_active ht hV hactive hz hd
  have hncard : neighbors.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hmass := projectionLaw_mass_ge_prefixes n ht s
    (MeasurableSet.biUnion neighbors.countable_toSet (fun q _ => closedGrid_measurable n q))
    (terminalWords n k t) (terminalWords_subset n k t) (by
      intro i hi y hy
      have hlisted := Finset.mem_union.mp hi
      have he : gridIndex n (prefixStart n i t) = k ∨ gridIndex n (prefixStart n i t)+1 = k :=
        by
          simp only [Finset.mem_filter] at hlisted
          exact hlisted.imp And.right And.right
      have hy' := gridIndex_word n i ht hy
      refine mem_iUnion₂.mpr ⟨gridIndex n y, ?_, gridIndex_mem n ((prefixStart_nonneg n i ht).trans hy.1)⟩
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
      omega)
  have hs : (projectionLaw t).real s ≤ 3*(V*gridWidth n) := by
    calc
      _ ≤ ∑ q ∈ neighbors, (projectionLaw t).real (closedGrid n q) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ neighbors, V*gridWidth n := Finset.sum_le_sum hnm
      _ = (neighbors.card:ℝ)*(V*gridWidth n) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hncard) (mul_nonneg hV (gridWidth_pos n).le)
  have hle := hmass.trans hs
  rw [div_eq_mul_inv] at hle
  change ↑(terminalWords n k t).card * gridWidth n ≤ 3*(V*gridWidth n) at hle
  rw [← mul_assoc] at hle
  exact (mul_le_mul_iff_left₀ (gridWidth_pos n)).mp hle

theorem actual_terminal_copyCover (n r : ℕ) {t V : ℝ} (ht : 0 ≤ t) :
    CopyCover (r+n+1) n (r+1) t (stopCutoff (firstHeavy (projectionLaw t) V n))
      (terminalCells n t V) (fun k => terminalWords n k t) (fun i => prefixStart n i t) := by
  classical
  rw [show r+n+1 = r+1+n by omega]
  apply CopyCover.of_prefix_intervals ht
  filter_upwards [volume.ae_ne (1:ℝ)] with x hx
  have hb := stopCutoff_bounds (firstHeavy (projectionLaw t) V n) x
  refine ⟨hb.1,hb.2,fun hg hz => ?_⟩
  have hunit := Z_pos_subset (r+1+n) ht hz
  have hk : gridIndex n x < 4^n := by
    apply (Nat.floor_lt (div_nonneg hunit.1 (gridWidth_pos n).le)).mpr
    rw [div_lt_iff₀ (gridWidth_pos n)]
    simpa [gridWidth] using lt_of_le_of_ne hunit.2 hx
  refine ⟨gridIndex n x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,x,gridIndex_mem n hunit.1,hg⟩,?_⟩
  intro i hi hxi
  rcases gridIndex_word n i ht hxi with he | he
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he.symm⟩)

/-- Stopped-energy (6) for the genuine infinite projected law and its actual
first-heavy cutoff. The constant is six at every terminal depth. -/
theorem firstHeavy_terminal_energy (n r : ℕ) {t V : ℝ} (ht : 0 ≤ t) (hV : 1 ≤ V) :
    (∫ x, stopCutoff (firstHeavy (projectionLaw t) V n) x * Z (r+n+1) t x ^ 2) ≤
      6*V*energy (r+1) t := by
  apply terminal_copy_energy_le (by linarith : 0 < V)
    (fun j => stopCutoff (firstHeavy (projectionLaw t) V j))
    (terminalCells n t V) (fun k => terminalWords n k t) (fun i => prefixStart n i t)
    (actual_terminal_copyCover n r ht) (fun k hk => terminalWords_card ht (by linarith) hk)
  exact_mod_cast terminalWords_total n t (terminalCells n t V)


end Favard
