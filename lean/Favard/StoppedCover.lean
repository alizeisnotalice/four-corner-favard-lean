import Favard.ProjectionLaw
import Favard.Stopping

/-! First-heavy base-four cells and their geometric stopping cover. -/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
namespace Favard

abbrev GridCell := ℕ × ℕ

def cellWidth (c : GridCell) : ℝ := ((4:ℝ)^c.1)⁻¹
def cellLeft (c : GridCell) : ℝ := c.2 * cellWidth c
def gridInterval (c : GridCell) : Set ℝ := Ico (cellLeft c) (cellLeft c + cellWidth c)

theorem cellWidth_pos (c : GridCell) : 0 < cellWidth c := by unfold cellWidth; positivity

def cellsThrough (n : ℕ) : Finset GridCell :=
  (Finset.range (n+1)).biUnion fun j => (Finset.range (4^j)).image (fun i => (j,i))

theorem mem_cellsThrough {n : ℕ} {c : GridCell} :
    c ∈ cellsThrough n ↔ c.1 ≤ n ∧ c.2 < 4^c.1 := by
  rcases c with ⟨j,i⟩
  simp [cellsThrough, and_left_comm, and_comm]

def cellHeavy (μ : Measure ℝ) (V : ℝ) (c : GridCell) : Prop :=
  V * cellWidth c < μ.real (gridInterval c)

def firstHeavy (μ : Measure ℝ) (V : ℝ) (n : ℕ) : Finset GridCell := by
  classical
  exact (cellsThrough n).filter fun c => cellHeavy μ V c ∧
    ∀ d : GridCell, d.1 < c.1 → d.2 < 4^d.1 → cellHeavy μ V d →
      Disjoint (gridInterval d) (gridInterval c)

theorem mem_firstHeavy {μ : Measure ℝ} {V : ℝ} {n : ℕ} {c : GridCell} :
    c ∈ firstHeavy μ V n ↔ (c.1 ≤ n ∧ c.2 < 4^c.1) ∧ cellHeavy μ V c ∧
      ∀ d : GridCell, d.1 < c.1 → d.2 < 4^d.1 → cellHeavy μ V d →
        Disjoint (gridInterval d) (gridInterval c) := by
  classical
  simp only [firstHeavy, Finset.mem_filter, mem_cellsThrough]

theorem root_not_cellHeavy (μ : Measure ℝ) [IsProbabilityMeasure μ] {V : ℝ} (hV : 1 ≤ V) :
    ¬ cellHeavy μ V (0,0) := by
  have h : μ.real (gridInterval (0,0)) ≤ 1 := measureReal_le_one
  simpa [cellHeavy, cellWidth] using not_lt.mpr (h.trans hV)

private theorem gridInterval_disjoint_of_same_level {j i k : ℕ} (h : i < k) :
    Disjoint (gridInterval (j,i)) (gridInterval (j,k)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h' : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
  let w : ℝ := ((4:ℝ)^j)⁻¹
  have hw : 0 < w := by dsimp [w]; positivity
  change ↑i*w ≤ x ∧ x < ↑i*w+w at hx
  change ↑k*w ≤ x ∧ x < ↑k*w+w at hy
  linarith only [hx.2, hy.1, mul_le_mul_of_nonneg_right h' hw.le]

theorem firstHeavy_disjoint (μ : Measure ℝ) (V : ℝ) (n : ℕ) :
    PairwiseDisjoint (↑(firstHeavy μ V n)) gridInterval := by
  rintro ⟨j,i⟩ hc ⟨k,b⟩ hd hne
  have hc' := mem_firstHeavy.mp hc
  have hd' := mem_firstHeavy.mp hd
  rcases lt_trichotomy j k with h | rfl | h
  · exact hd'.2.2 _ h hc'.1.2 hc'.2.1
  · rcases lt_trichotomy i b with h | rfl | h
    · exact gridInterval_disjoint_of_same_level h
    · exact (hne rfl).elim
    · exact (gridInterval_disjoint_of_same_level h).symm
  · exact (hc'.2.2 _ h hd'.1.2 hd'.2.1).symm

/-- Stopped-energy (2), including arbitrary depths and the empty family. -/
theorem firstHeavy_length (μ : Measure ℝ) [IsProbabilityMeasure μ] {V : ℝ}
    (hV : 0 < V) (n : ℕ) : (∑ c ∈ firstHeavy μ V n, cellWidth c) ≤ 1/V := by
  apply (le_div_iff₀ hV).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ c ∈ firstHeavy μ V n, μ.real (gridInterval c) :=
      Finset.sum_le_sum fun c hc => by
        rw [mul_comm]
        exact (mem_firstHeavy.mp hc).2.1.le
    _ = μ.real (⋃ c ∈ firstHeavy μ V n, gridInterval c) :=
      (measureReal_biUnion_finset (firstHeavy_disjoint μ V n) (fun _ _ => measurableSet_Ico)).symm
    _ ≤ 1 := measureReal_le_one

/-- The paper's ramp from zero at distance one cell width to one at
distance two cell widths, expressed in coordinates on the real line. -/
def cellBarrier (c : GridCell) (x : ℝ) : ℝ :=
  min 1 (max 0 (max (cellLeft c-x) (x-(cellLeft c + cellWidth c)) / cellWidth c - 1))

def stopCutoff (cells : Finset GridCell) (x : ℝ) : ℝ :=
  cells.fold min 1 (fun c => cellBarrier c x)

theorem stopCutoff_bounds (s : Finset GridCell) (x : ℝ) :
    0 ≤ stopCutoff s x ∧ stopCutoff s x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stopCutoff]
  | insert c s h ih =>
    rw [stopCutoff, Finset.fold_insert h]
    exact ⟨le_min (le_min zero_le_one (le_max_left _ _)) ih.1, (min_le_right _ _).trans ih.2⟩

theorem continuous_stopCutoff (s : Finset GridCell) : Continuous (stopCutoff s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert c s h ih =>
    have he : stopCutoff (insert c s) = fun x => min (cellBarrier c x) (stopCutoff s x) :=
      funext fun x => Finset.fold_insert h
    rw [he]
    apply Continuous.min _ ih
    unfold cellBarrier
    fun_prop

private theorem stopCutoff_eq_one (s : Finset GridCell) {x : ℝ}
    (h : ∀ c ∈ s, cellBarrier c x = 1) : stopCutoff s x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stopCutoff]
  | insert c s hh ih =>
    rw [stopCutoff, Finset.fold_insert hh, h c (Finset.mem_insert_self _ _)]
    change min 1 (stopCutoff s x) = 1
    simp [ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

def wordHull (n i : ℕ) (t : ℝ) : Set ℝ :=
  Icc (prefixStart n i t) (prefixStart n i t + ((4:ℝ)^n)⁻¹)

def descendantSet (n i : ℕ) (t : ℝ) : Set ℝ :=
  {x | 0 < Z n t (4^n * (x-prefixStart n i t))}

theorem descendantSet_subset (n i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    descendantSet n i t ⊆ wordHull n i t := by
  intro x hx
  have h := Z_pos_subset n ht hx
  have hp : 0 < (4:ℝ)^n := by positivity
  have hl := (mul_nonneg_iff_of_pos_left hp).mp h.1
  have hh := (le_div_iff₀' hp).mpr h.2
  rw [one_div] at hh
  exact ⟨sub_nonneg.mp hl, by linarith only [hh]⟩

theorem descendantSet_length (n i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (descendantSet n i t) = ((4:ℝ)^n)⁻¹ * hit t n := by
  have he : descendantSet n i t =
      (fun x : ℝ => -prefixStart n i t + x) ⁻¹'
        ((fun y : ℝ => 4^n * y) ⁻¹' {z | 0 < Z n t z}) := by
    ext x
    simp [descendantSet, sub_eq_add_neg, add_comm]
  rw [he, Measure.real, measure_preimage_add, Real.volume_preimage_mul_left (by positivity),
    ENNReal.toReal_mul, abs_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
  exact congrArg (fun z => ((4:ℝ)^n)⁻¹ * z) (volume_Z_pos n ht)

/-- A point in a depth-2n projection has some contributing depth-n prefix. -/
theorem exists_descendant {t x : ℝ} (n : ℕ) (hx : 0 < Z (2*n) t x) :
    ∃ i ∈ Finset.range (4^n), x ∈ descendantSet n i t := by
  rw [two_mul, Z_prefix_expansion, copySum] at hx
  exact (Finset.sum_pos_iff_of_nonneg (fun _ _ => Z_nonneg _ _ _)).mp hx

def expandedCell (c : GridCell) : Set ℝ :=
  Icc (cellLeft c - 3*cellWidth c) (cellLeft c + 4*cellWidth c)

private theorem expandedCell_length (c : GridCell) :
    volume.real (expandedCell c) = 7 * cellWidth c := by
  rw [expandedCell, Real.volume_real_Icc_of_le (by linarith [cellWidth_pos c])]
  ring

private theorem near_word_subset {n i : ℕ} {t x : ℝ} {c : GridCell}
    (hc : c.1 ≤ n) (hx : x ∈ wordHull n i t) (hb : cellBarrier c x ≠ 1) :
    wordHull n i t ⊆ expandedCell c := by
  have hw := cellWidth_pos c
  have hsmall : ((4:ℝ)^n)⁻¹ ≤ cellWidth c :=
    inv_anti₀ (by positivity : 0 < (4:ℝ)^c.1) (pow_le_pow_right₀ (by norm_num) hc)
  have hh : max (cellLeft c-x) (x-(cellLeft c+cellWidth c)) / cellWidth c < 2 := by
    by_contra! hh
    apply hb
    unfold cellBarrier
    apply min_eq_left
    exact (show 1 ≤ max (cellLeft c-x) (x-(cellLeft c+cellWidth c)) / cellWidth c-1 by linarith).trans
      (le_max_right _ _)
  have hm := (div_lt_iff₀ hw).mp hh
  have ha := (le_max_left (cellLeft c-x) (x-(cellLeft c+cellWidth c))).trans_lt hm
  have hb' := (le_max_right (cellLeft c-x) (x-(cellLeft c+cellWidth c))).trans_lt hm
  intro y hy
  exact ⟨by linarith only [ha, hx.2, hy.1, hsmall], by linarith only [hb', hx.1, hy.2, hsmall]⟩

/-- Stopped-energy (3), for the common probability law and the actual
first-heavy cutoff. A near word lies in a seven-width cell expansion.
Every far word contributes its full prefix mass to the cutoff integral. -/
theorem firstHeavy_cover (n : ℕ) {t V : ℝ} (ht : 0 ≤ t) (hV : 1 ≤ V) :
    hit t (2*n) ≤ 7 / V + hit t n *
      (∫ x, stopCutoff (firstHeavy (projectionLaw t) V n) x ∂projectionLaw t) := by
  classical
  let cells := firstHeavy (projectionLaw t) V n
  let g := stopCutoff cells
  let good := (Finset.range (4^n)).filter fun i =>
    ∀ x ∈ wordHull n i t, ∀ c ∈ cells, cellBarrier c x = 1
  let U := ⋃ c ∈ cells, expandedCell c
  let S := ⋃ i ∈ good, descendantSet n i t
  have hu : volume U ≠ ⊤ := measure_biUnion_ne_top cells.finite_toSet
    (fun _ _ => measure_Icc_lt_top.ne)
  have hs : volume S ≠ ⊤ := measure_biUnion_ne_top good.finite_toSet fun i _ =>
    measure_ne_top_of_subset (descendantSet_subset n i ht) measure_Icc_lt_top.ne
  have hcover : {x | 0 < Z (2*n) t x} ⊆ U ∪ S := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := exists_descendant n hx
    by_cases hg : i ∈ good
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,hg,hx'⟩)
    · have hh : ¬ (∀ y ∈ wordHull n i t, ∀ c ∈ cells, cellBarrier c y = 1) :=
        fun hh => hg (Finset.mem_filter.mpr ⟨hi,hh⟩)
      push Not at hh
      obtain ⟨y,hy,c,hc,hneq⟩ := hh
      exact Or.inl (mem_iUnion₂.mpr ⟨c,hc,near_word_subset (mem_firstHeavy.mp hc).1.1
        hy hneq (descendantSet_subset n i ht hx')⟩)
  have hU : volume.real U ≤ 7/V := by
    calc
      _ ≤ ∑ c ∈ cells, volume.real (expandedCell c) := measureReal_biUnion_finset_le _ _
      _ = 7 * ∑ c ∈ cells, cellWidth c := by simp_rw [expandedCell_length]; rw [Finset.mul_sum]
      _ ≤ 7*(1/V) := mul_le_mul_of_nonneg_left (firstHeavy_length _ (by linarith : 0 < V) n) (by norm_num)
      _ = _ := by ring
  have hS : volume.real S ≤ ↑good.card / (4:ℝ)^n * hit t n := by
    calc
      _ ≤ ∑ i ∈ good, volume.real (descendantSet n i t) := measureReal_biUnion_finset_le _ _
      _ = _ := by simp only [descendantSet_length _ _ ht, Finset.sum_const, nsmul_eq_mul]; ring
  have hint : Integrable g (projectionLaw t) := by
    apply (integrable_const (1:ℝ)).mono' (continuous_stopCutoff cells).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (stopCutoff_bounds cells x).1]
    exact (stopCutoff_bounds cells x).2
  have hmass : ↑good.card / (4:ℝ)^n ≤ ∫ x, g x ∂projectionLaw t :=
    projectionLaw_integral_ge_prefixes n ht g (continuous_stopCutoff cells).measurable hint
      (Eventually.of_forall fun x => (stopCutoff_bounds cells x).1) good
      (Finset.filter_subset _ _) fun _ hi x hx =>
        stopCutoff_eq_one cells ((Finset.mem_filter.mp hi).2 x hx)
  calc
    _ = volume.real {x | 0 < Z (2*n) t x} := (volume_Z_pos _ ht).symm
    _ ≤ volume.real (U ∪ S) := measureReal_mono hcover (measure_union_ne_top hu hs)
    _ ≤ volume.real U + volume.real S := measureReal_union_le _ _
    _ ≤ _ := add_le_add hU (hS.trans (by
      rw [mul_comm (hit t n)]
      exact mul_le_mul_of_nonneg_right hmass (hit_nonneg ht _)))

theorem firstHeavy_mono (μ : Measure ℝ) (V : ℝ) {m n : ℕ} (h : m ≤ n) :
    firstHeavy μ V m ⊆ firstHeavy μ V n := by
  intro c hc
  obtain ⟨⟨hc,hb⟩, hh, hd⟩ := mem_firstHeavy.mp hc
  exact mem_firstHeavy.mpr ⟨⟨hc.trans h, hb⟩, hh, hd⟩

theorem stopCutoff_antitone {s u : Finset GridCell} (h : s ⊆ u) (x : ℝ) :
    stopCutoff u x ≤ stopCutoff s x :=
  (Finset.le_fold_min _).mpr ⟨(stopCutoff_bounds u x).2,
    fun c hc => (Finset.fold_min_le _).mpr (Or.inr ⟨c,h hc,le_rfl⟩)⟩

theorem stopCutoff_root (μ : Measure ℝ) [IsProbabilityMeasure μ] {V : ℝ} (hV : 1 ≤ V) :
    stopCutoff (firstHeavy μ V 0) = fun _ => 1 := by
  have he : firstHeavy μ V 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨j,i⟩ hc
    obtain ⟨⟨hj,hi⟩, hh, _⟩ := mem_firstHeavy.mp hc
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    obtain rfl : i = 0 := by simpa using hi
    exact root_not_cellHeavy μ hV hh
  rw [he]
  rfl

theorem cellBarrier_lipschitz (c : GridCell) : LipschitzWith ((4:ℝ≥0)^c.1) (cellBarrier c) := by
  let a := cellLeft c
  let w := cellWidth c
  let f := fun x : ℝ => max (a-x) (x-(a+w))
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_le_add
    intro x y
    change max (a-x) (x-(a+w)) ≤ max (a-y) (y-(a+w)) + dist x y
    rw [Real.dist_eq]
    exact max_le (by linarith only [le_max_left (a-y) (y-(a+w)), neg_abs_le (x-y)])
      (by linarith only [le_max_right (a-y) (y-(a+w)), le_abs_self (x-y)])
  have hh : LipschitzWith ((4:ℝ≥0)^c.1) (fun x => f x / w - 1) := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    have h := hf.le_add_mul x y
    simp only [NNReal.coe_one, one_mul] at h
    change f x / ((4:ℝ)^c.1)⁻¹ - 1 ≤ f y / ((4:ℝ)^c.1)⁻¹ - 1 + _ * dist x y
    simp only [div_inv_eq_mul, NNReal.coe_pow, NNReal.coe_ofNat]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (4:ℝ)^c.1 by positivity)]
  exact (hh.const_max 0).const_min 1

theorem stopCutoff_lipschitz (n : ℕ) (s : Finset GridCell) (hs : ∀ c ∈ s, c.1 ≤ n) :
    LipschitzWith ((4:ℝ≥0)^n) (stopCutoff s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (LipschitzWith.const (1:ℝ)).weaken (by positivity)
  | insert c s hc ih =>
    have hl := (cellBarrier_lipschitz c).weaken
      (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0) ≤ 4) (hs c (Finset.mem_insert_self _ _)))
    have hr := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    have he : stopCutoff (insert c s) = fun x => min (cellBarrier c x) (stopCutoff s x) :=
      funext fun x => Finset.fold_insert hc
    rw [he]
    simpa using hl.min hr

/-- A finer base-four cell intersecting a coarser one is contained in it.
Half-open intervals assign every internal grid boundary consistently. -/
theorem gridInterval_subset_of_inter {c d : GridCell} (hdepth : c.1 ≤ d.1)
    (h : ¬ Disjoint (gridInterval c) (gridInterval d)) : gridInterval d ⊆ gridInterval c := by
  rcases c with ⟨j,b⟩
  rcases d with ⟨k,i⟩
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hdepth
  let P : ℕ := 4^e
  let w : ℝ := ((4:ℝ)^(j+e))⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hco : cellWidth (j,b) = (P:ℝ)*w := by
    change ((4:ℝ)^j)⁻¹ = ((4^e:ℕ):ℝ) * ((4:ℝ)^(j+e))⁻¹
    push_cast
    rw [pow_add, mul_inv]
    field_simp
  have hA : gridInterval (j,b) = Ico (((b*P:ℕ):ℝ)*w) ((((b+1)*P:ℕ):ℝ)*w) := by
    unfold gridInterval cellLeft
    rw [hco]
    push_cast
    congr 1 <;> ring
  have hB : gridInterval (j+e,i) = Ico ((i:ℝ)*w) (((i+1:ℕ):ℝ)*w) := by
    unfold gridInterval cellLeft
    change Ico ((i:ℝ)*w) ((i:ℝ)*w+w) = _
    push_cast
    congr 1
    ring
  rw [hA,hB] at h ⊢
  obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
  have hl : b*P < i+1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hw).mp (hx.1.trans_lt hy.2)
  have hu : i < (b+1)*P := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hw).mp (hy.1.trans_lt hx.2)
  exact Ico_subset_Ico (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hl) hw.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hu) hw.le)

/-- Every heavy cell has an actual stopped ancestor, possibly itself. -/
theorem exists_firstHeavy_ancestor {μ : Measure ℝ} {V : ℝ} {j i : ℕ}
    (hi : i < 4^j) (hh : cellHeavy μ V (j,i)) :
    ∃ c ∈ firstHeavy μ V j, gridInterval (j,i) ⊆ gridInterval c := by
  classical
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    by_cases hm : (j,i) ∈ firstHeavy μ V j
    · exact ⟨_,hm,Subset.rfl⟩
    · have hn : ¬ ∀ d : GridCell, d.1 < j → d.2 < 4^d.1 → cellHeavy μ V d →
          Disjoint (gridInterval d) (gridInterval (j,i)) :=
        fun h => hm (mem_firstHeavy.mpr ⟨⟨le_rfl,hi⟩,hh,h⟩)
      push Not at hn
      obtain ⟨⟨k,b⟩,hk,hb,hheavy,hinter⟩ := hn
      obtain ⟨c,hc,hsub⟩ := ih k hk hb hheavy
      exact ⟨c,firstHeavy_mono μ V hk.le hc,
        (gridInterval_subset_of_inter hk.le hinter).trans hsub⟩

/-- An active point rules out every heavy cell within one level-j width,
including cells on the other side of a grid boundary. -/
theorem not_cellHeavy_of_active {μ : Measure ℝ} {V x z : ℝ} {j i : ℕ}
    (hi : i < 4^j) (hg : 0 < stopCutoff (firstHeavy μ V j) x)
    (hz : z ∈ Icc (cellLeft (j,i)) (cellLeft (j,i) + cellWidth (j,i)))
    (hd : |x-z| ≤ cellWidth (j,i)) : ¬ cellHeavy μ V (j,i) := by
  intro hheavy
  obtain ⟨c,hc,hsub⟩ := exists_firstHeavy_ancestor hi hheavy
  have hbc : cellWidth (j,i) ≤ cellWidth c :=
    inv_anti₀ (by positivity : 0 < (4:ℝ)^c.1)
      (pow_le_pow_right₀ (by norm_num) (mem_firstHeavy.mp hc).1.1)
  have hcl := closure_mono hsub
  simp only [gridInterval, closure_Ico (ne_of_lt (lt_add_of_pos_right _ (cellWidth_pos _)))] at hcl
  have hz' := hcl hz
  have hb : cellBarrier c x = 0 := by
    have hm : max (cellLeft c-x) (x-(cellLeft c+cellWidth c)) ≤ cellWidth c :=
      max_le (by linarith only [hz'.1, (abs_le.mp hd).1, hbc])
        (by linarith only [hz'.2, (abs_le.mp hd).2, hbc])
    have hdiv := (div_le_one (cellWidth_pos c)).mpr hm
    simp only [cellBarrier, max_eq_left (sub_nonpos.mpr hdiv), min_eq_right zero_le_one]
  have hle : stopCutoff (firstHeavy μ V j) x ≤ cellBarrier c x :=
    (Finset.fold_min_le _).mpr (Or.inr ⟨c,hc,le_rfl⟩)
  linarith only [hle, hg, hb]

/-- Every strict drop in the cutoff comes from a new stopped cell at precisely
the current depth and lies in its two-width neighborhood. -/
theorem exists_cell_of_stopCutoff_drop {μ : Measure ℝ} {V x : ℝ} {j : ℕ}
    (h : stopCutoff (firstHeavy μ V (j+1)) x < stopCutoff (firstHeavy μ V j) x) :
    0 < stopCutoff (firstHeavy μ V j) x ∧
      ∃ c ∈ firstHeavy μ V (j+1), c.1 = j+1 ∧
        cellLeft c - 2*cellWidth c < x ∧ x < cellLeft c + 3*cellWidth c := by
  refine ⟨lt_of_le_of_lt (stopCutoff_bounds _ _).1 h, ?_⟩
  obtain h1 | ⟨c,hc,hc'⟩ := (Finset.fold_min_lt _).mp h
  · exact (not_lt_of_ge (stopCutoff_bounds _ _).2 h1).elim
  have hd : c.1 = j+1 := by
    have hmem := mem_firstHeavy.mp hc
    by_contra! hne
    have hle : c.1 ≤ j := by omega
    have hold : c ∈ firstHeavy μ V j :=
      mem_firstHeavy.mpr ⟨⟨hle,hmem.1.2⟩,hmem.2⟩
    have hle : stopCutoff (firstHeavy μ V j) x ≤ cellBarrier c x :=
      (Finset.fold_min_le _).mpr (Or.inr ⟨c,hold,le_rfl⟩)
    exact not_lt_of_ge hle hc'
  have hmin : cellBarrier c x < 1 := lt_of_lt_of_le hc' (stopCutoff_bounds _ _).2
  change min 1 _ < (1:ℝ) at hmin
  have hv := (min_lt_iff.mp hmin).resolve_left (lt_irrefl _)
  have ha := (le_max_right _ _).trans_lt hv
  have hm := (div_lt_iff₀ (cellWidth_pos c)).mp
    (show max (cellLeft c-x) (x-(cellLeft c+cellWidth c)) / cellWidth c < 2 by linarith only [ha])
  exact ⟨c,hc,hd,by linarith only [(le_max_left _ _).trans_lt hm],
    by linarith only [(le_max_right _ _).trans_lt hm]⟩


end Favard
