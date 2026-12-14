import Favard.TerminalStops

/-! The change-of-cutoff energy of the actual first-heavy stopping family. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def newStops (μ : Measure ℝ) (V : ℝ) (j : ℕ) : Finset GridCell :=
  (firstHeavy μ V (j+1)).filter fun c => c.1 = j+1

def dropWords (j : ℕ) (t V : ℝ) (c : GridCell) : Finset ℕ := by
  classical
  exact (Finset.range (4^(j+1))).filter fun i => ∃ x ∈ wordHull (j+1) i t,
    0 < stopCutoff (firstHeavy (projectionLaw t) V j) x ∧
      cellLeft c - 2*cellWidth c < x ∧ x < cellLeft c + 3*cellWidth c

theorem gridWidth_succ (j : ℕ) : 4 * gridWidth (j+1) = gridWidth j := by
  unfold gridWidth
  rw [pow_succ, mul_inv]
  ring

private def parentNeighbors (b : ℕ) : Finset ℕ := {b/4-1,b/4,b/4+1}

/-- The seven-width expansion of a level-(j+1) cell meets, in its interior,
at most three consecutive parent cells. -/
private theorem parentIndex_mem {j b : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hl : ((b:ℝ)-3)*gridWidth (j+1) < y) (hh : y < ((b:ℝ)+4)*gridWidth (j+1)) :
    gridIndex j y ∈ parentNeighbors b := by
  let q := gridIndex j y
  let m := b/4
  let w := gridWidth (j+1)
  have hw : 0 < w := gridWidth_pos _
  have hq := gridIndex_bounds j hy
  rw [← gridWidth_succ] at hq
  change (q:ℝ)*(4*w) ≤ y ∧ y < ((q:ℝ)+1)*(4*w) at hq
  have hb₁ : 4*m ≤ b := by dsimp [m]; omega
  have hb₂ : b ≤ 4*m+3 := by dsimp [m]; omega
  have hr₁ : (4:ℝ)*m ≤ b := by exact_mod_cast hb₁
  have hr₂ : (b:ℝ) ≤ 4*m+3 := by exact_mod_cast hb₂
  change ((b:ℝ)-3)*w < y at hl
  change y < ((b:ℝ)+4)*w at hh
  have hmax : q ≤ m+1 := by
    by_contra! hn
    have hr : (m:ℝ)+2 ≤ q := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_right hr hw.le, mul_le_mul_of_nonneg_right hr₂ hw.le, hq.1, hh, hw]
  have hmin : m ≤ q+1 := by
    by_contra! hn
    have hr : (q:ℝ)+2 ≤ m := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_right hr hw.le, mul_le_mul_of_nonneg_right hr₁ hw.le, hq.2, hl, hw]
  change q ∈ ({m-1,m,m+1}:Finset ℕ)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem dropWords_geometry {j i : ℕ} {c : GridCell} {t V y : ℝ}
    (hd : c.1 = j+1) (hi : i ∈ dropWords j t V c) (hy : y ∈ wordHull (j+1) i t) :
    ∃ x, 0 < stopCutoff (firstHeavy (projectionLaw t) V j) x ∧ |x-y| ≤ gridWidth (j+1) ∧
      ((c.2:ℝ)-3)*gridWidth (j+1) < y ∧ y < ((c.2:ℝ)+4)*gridWidth (j+1) := by
  classical
  obtain ⟨_,x,hx,hg,h₁,h₂⟩ := Finset.mem_filter.mp hi
  have hh : cellWidth c = gridWidth (j+1) := by simp only [cellWidth, gridWidth, hd]
  unfold cellLeft at h₁ h₂
  rw [hh] at h₁ h₂
  change prefixStart (j+1) i t ≤ x ∧ x ≤ prefixStart (j+1) i t + gridWidth (j+1) at hx
  change prefixStart (j+1) i t ≤ y ∧ y ≤ prefixStart (j+1) i t + gridWidth (j+1) at hy
  refine ⟨x,hg,abs_le.mpr ⟨by linarith only [hx.1,hy.2], by linarith only [hx.2,hy.1]⟩,?_,?_⟩
  · nlinarith only [h₁,hx.2,hy.1]
  · nlinarith only [h₂,hx.1,hy.2]

/-- The exact prefix mixture pays for all the labeled words near one new stop.
The three relevant parent cells give the stronger bound 12V. -/
theorem dropWords_card {j : ℕ} {c : GridCell} {t V : ℝ} (ht : 0 ≤ t) (hV : 0 ≤ V)
    (hd : c.1 = j+1) : ((dropWords j t V c).card:ℝ) ≤ 12*V := by
  classical
  let words := dropWords j t V c
  let parents := (parentNeighbors c.2).filter fun q => ∃ i ∈ words, ∃ y ∈ wordHull (j+1) i t,
    gridIndex j y = q
  let s := ⋃ q ∈ parents, closedGrid j q
  have hbound (q : ℕ) (hq : q ∈ parents) : (projectionLaw t).real (closedGrid j q) ≤ V*gridWidth j := by
    obtain ⟨_,i,hi,y,hy,rfl⟩ := Finset.mem_filter.mp hq
    obtain ⟨x,hg,hdist,_,_⟩ := dropWords_geometry hd hi hy
    apply closedGrid_mass_bound_of_active ht hV hg (gridIndex_mem j ((prefixStart_nonneg _ _ ht).trans hy.1))
    exact hdist.trans (by linarith only [gridWidth_succ j, gridWidth_pos (j+1)])
  have hcard : parents.card ≤ 3 := by
    refine (Finset.card_filter_le _ _).trans ?_
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hmass := projectionLaw_mass_ge_prefixes (j+1) ht s
    (MeasurableSet.biUnion parents.countable_toSet (fun q _ => closedGrid_measurable j q))
    words (Finset.filter_subset _ _) (by
      intro i hi y hy
      have hpos := (prefixStart_nonneg _ _ ht).trans hy.1
      obtain ⟨_,_,_,hl,hh⟩ := dropWords_geometry hd hi hy
      refine mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨parentIndex_mem hpos hl hh,i,hi,y,hy,rfl⟩,gridIndex_mem j hpos⟩)
  have hs : (projectionLaw t).real s ≤ 3*(V*gridWidth j) := by
    calc
      _ ≤ ∑ q ∈ parents, (projectionLaw t).real (closedGrid j q) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ parents, V*gridWidth j := Finset.sum_le_sum hbound
      _ = (parents.card:ℝ)*(V*gridWidth j) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hV (gridWidth_pos j).le)
  have hle := hmass.trans hs
  rw [div_eq_mul_inv] at hle
  change (words.card:ℝ)*gridWidth (j+1) ≤ 3*(V*gridWidth j) at hle
  rw [← gridWidth_succ j] at hle
  apply (mul_le_mul_iff_left₀ (gridWidth_pos (j+1))).mp
  linarith only [hle]

theorem newStops_length (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {V : ℝ} (hV : 0 < V) :
    (∑ j ∈ Finset.range n, ∑ _c ∈ newStops μ V j, gridWidth (j+1)) ≤ 1/V := by
  classical
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (newStops μ V) := by
    intro j _ k _ h
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    have hj : c.1 = j+1 := (Finset.mem_filter.mp hc).2
    have hk : c.1 = k+1 := (Finset.mem_filter.mp hc').2
    omega
  calc
    _ = ∑ j ∈ Finset.range n, ∑ c ∈ newStops μ V j, cellWidth c := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c hc => ?_
      simp only [gridWidth, cellWidth, (Finset.mem_filter.mp hc).2]
    _ = ∑ c ∈ (Finset.range n).biUnion (newStops μ V), cellWidth c := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ c ∈ firstHeavy μ V n, cellWidth c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun c _ _ => (cellWidth_pos c).le)
      intro c hc
      obtain ⟨j,hj,hc⟩ := Finset.mem_biUnion.mp hc
      exact firstHeavy_mono _ _ (Finset.mem_range.mp hj) (Finset.mem_filter.mp hc).1
    _ ≤ _ := firstHeavy_length μ hV n

theorem actual_drop_copyCover (j r : ℕ) {t V : ℝ} (ht : 0 ≤ t) :
    CopyCover (r+j+1) (j+1) r t
      (stopCutoff (firstHeavy (projectionLaw t) V j) - stopCutoff (firstHeavy (projectionLaw t) V (j+1)))
      (newStops (projectionLaw t) V j) (dropWords j t V) (fun i => prefixStart (j+1) i t) := by
  classical
  rw [Nat.add_assoc r j 1]
  refine CopyCover.of_prefix_intervals (j := j+1) (l := r) (t := t)
    (cells := newStops (projectionLaw t) V j) (words := dropWords j t V) ht ?_
  refine Eventually.of_forall fun x => ?_
  let gj := stopCutoff (firstHeavy (projectionLaw t) V j) x
  let gn := stopCutoff (firstHeavy (projectionLaw t) V (j+1)) x
  have hle : gn ≤ gj := stopCutoff_antitone (firstHeavy_mono _ _ (Nat.le_succ j)) x
  change 0 ≤ gj-gn ∧ gj-gn ≤ 1 ∧ _
  refine ⟨sub_nonneg.mpr hle, ?_, ?_⟩
  · exact le_trans (sub_le_self _ (stopCutoff_bounds _ x).1) (stopCutoff_bounds _ x).2
  · intro hg _
    obtain ⟨ha,c,hc,hd,hl,hh⟩ := exists_cell_of_stopCutoff_drop (sub_pos.mp hg)
    refine ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩,?_⟩
    intro i hi hxi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,x,hxi,ha,hl,hh⟩

/-- Stopped-energy (5) for the actual cutoffs. Three parent grid cells
give the constant 144, which also implies the stated constant 256. -/
theorem firstHeavy_drop_energy (n r : ℕ) {t V : ℝ} (ht : 0 ≤ t) (hV : 1 ≤ V) :
    (∑ j ∈ Finset.range n, ∫ x,
      (stopCutoff (firstHeavy (projectionLaw t) V j) x -
        stopCutoff (firstHeavy (projectionLaw t) V (j+1)) x) * Z (r+j+1) t x ^ 2) ≤
      144 * V * energy r t := by
  have hv : 0 < V := by linarith
  have hE : 0 ≤ energy r t := zero_le_one.trans (energy_ge_one r t)
  let C := newStops (projectionLaw t) V
  calc
    _ ≤ (144 * V^2 * energy r t) *
        (∑ j ∈ Finset.range n, ∑ _c ∈ C j, gridWidth (j+1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => (actual_drop_copyCover j r ht).integral_le.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have h := pow_le_pow_left₀ (by positivity)
        (dropWords_card (j := j) (c := c) ht hv.le (Finset.mem_filter.mp hc).2) 2
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (gridWidth_pos (j+1)).le) hE).trans_eq ?_
      ring
    _ ≤ (144 * V^2 * energy r t) * (1/V) :=
      mul_le_mul_of_nonneg_left (newStops_length n hv) (by positivity)
    _ = _ := by field_simp


end Favard
