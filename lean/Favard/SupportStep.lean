import Favard.StoppedCover

/-! Exact prefix splitting and the scalar jump estimate in the support-transfer proof. -/

noncomputable section
open Set MeasureTheory Filter
namespace Favard

/-- Depth-r descendants of one fixed depth-k prefix, in normalized coordinates. -/
def prefixSurvivors (k r i : ℕ) (t : ℝ) : Set ℝ :=
  {x | 0 < Z r t (4^k * (x - prefixStart k i t))}

theorem prefixSurvivors_diag (k i : ℕ) (t : ℝ) :
    prefixSurvivors k k i t = descendantSet k i t := rfl

theorem mem_prefixSurvivors_iff (k r : ℕ) (t x : ℝ) :
    0 < Z (r+k) t x ↔ ∃ i ∈ Finset.range (4^k), x ∈ prefixSurvivors k r i t := by
  rw [Z_prefix_expansion, copySum]
  exact Finset.sum_pos_iff_of_nonneg (fun _ _ => Z_nonneg _ _ _)

theorem measurable_supportZ (n : ℕ) (t : ℝ) : Measurable (Z n t) := by
  induction n with
  | zero => exact measurable_const.indicator measurableSet_Icc
  | succ n ih =>
    change Measurable (fun x : ℝ => _ + _ + _ + _)
    fun_prop

theorem measurableSet_prefixSurvivors (k r i : ℕ) (t : ℝ) :
    MeasurableSet (prefixSurvivors k r i t) := by
  change MeasurableSet {x : ℝ | 0 < Z r t _}
  apply measurableSet_lt measurable_const
  exact (measurable_supportZ r t).comp (by fun_prop)

theorem prefixSurvivors_subset (k r i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    prefixSurvivors k r i t ⊆ wordHull k i t := by
  intro x hx
  have h := Z_pos_subset r ht hx
  have hp : 0 < (4:ℝ)^k := by positivity
  have hl := (mul_nonneg_iff_of_pos_left hp).mp h.1
  have hh := (le_div_iff₀' hp).mpr h.2
  rw [one_div] at hh
  exact ⟨sub_nonneg.mp hl, by linarith only [hh]⟩

theorem prefixSurvivors_length (k r i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (prefixSurvivors k r i t) = ((4:ℝ)^k)⁻¹ * hit t r := by
  have he : prefixSurvivors k r i t =
      (fun x : ℝ => -prefixStart k i t + x) ⁻¹'
        ((fun y : ℝ => 4^k * y) ⁻¹' {z | 0 < Z r t z}) := by
    ext x
    simp [prefixSurvivors, sub_eq_add_neg, add_comm]
  rw [he, Measure.real, measure_preimage_add, Real.volume_preimage_mul_left (by positivity),
    ENNReal.toReal_mul, abs_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
  exact congrArg (fun z => ((4:ℝ)^k)⁻¹ * z) (volume_Z_pos r ht)

/-- Natural multiplicity, retaining the original closed endpoints. -/
def supportCount (k : ℕ) (t x : ℝ) : ℕ :=
  ∑ i ∈ Finset.range (4^k), (wordHull k i t).indicator (fun _ => (1:ℕ)) x

theorem supportCount_cast (k : ℕ) (t x : ℝ) : (supportCount k t x : ℝ) = Z k t x := by
  have h := Z_prefix_expansion k 0 t x
  rw [Nat.zero_add] at h
  rw [h, copySum, supportCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 < (4:ℝ)^k := by positivity
  have hm : 4^k * (x-prefixStart k i t) ∈ Icc (0:ℝ) 1 ↔ x ∈ wordHull k i t := by
    simp only [wordHull, mem_Icc, mul_nonneg_iff_of_pos_left hp, sub_nonneg,
      ← le_div_iff₀' hp, one_div]
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨hx, by linarith only [hy]⟩
  by_cases hx : x ∈ wordHull k i t
  · rw [indicator_of_mem hx, Z, indicator_of_mem (hm.mpr hx)]
    norm_num
  · rw [indicator_of_notMem hx, Z, indicator_of_notMem (mt hm.mp hx)]
    norm_num

theorem measurable_supportCount (k : ℕ) (t : ℝ) : Measurable (supportCount k t) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.indicator measurableSet_Icc

def survivalTransform (k : ℕ) (t v : ℝ) : ℝ :=
  ∫ x : ℝ, 1 - (1-v)^(supportCount k t x)

theorem integrable_survivalTransform (k : ℕ) {t z : ℝ} (ht : 0 ≤ t)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Integrable (fun x : ℝ => 1 - z^(supportCount k t x)) := by
  have hm : Measurable (fun x : ℝ => z^(supportCount k t x)) :=
    (measurable_of_countable (f := fun m : ℕ => z^m)).comp (measurable_supportCount _ _)
  have hb : Integrable ((Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const measure_Icc_lt_top.ne)
  apply hb.mono' (measurable_const.sub hm).aestronglyMeasurable
  filter_upwards with x
  change ‖1 - z^(supportCount k t x)‖ ≤ _
  have h1 : z^(supportCount k t x) ≤ 1 := pow_le_one₀ hz hz'
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx]
    linarith only [pow_nonneg hz (supportCount k t x)]
  · have hh := le_antisymm (not_lt.mp (fun h => hx (Z_pos_subset k ht h))) (Z_nonneg k t x)
    have hz0 : supportCount k t x = 0 := by exact_mod_cast (supportCount_cast k t x).trans hh
    simp [hx, hz0]

private theorem prefix_integrableOn (k r i : ℕ) {t z : ℝ}
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    IntegrableOn (fun x : ℝ => z^(supportCount k t x)) (prefixSurvivors k r i t) := by
  have hm := (measurable_of_countable (f := fun m : ℕ => z^m)).comp (measurable_supportCount k t)
  apply (integrableOn_const (C := (1:ℝ)) (lt_of_le_of_lt
    (measure_mono (prefixSurvivors_subset k r i ht)) measure_Icc_lt_top).ne).mono' hm.aestronglyMeasurable
  filter_upwards with x
  change ‖z^(supportCount k t x)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz _)]
  exact pow_le_one₀ hz hz'

/-- The first (unconditional) inequality in the proof of (4). -/
theorem hit_prefix_split (k r : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    hit t (r+k) ≤ survivalTransform k t v +
      ∑ i ∈ Finset.range (4^k), ∫ x in prefixSurvivors k r i t, (1-v)^(supportCount k t x) := by
  classical
  let z := 1-v
  have hz : 0 ≤ z := sub_nonneg.mpr hv'
  have hz' : z ≤ 1 := sub_le_self _ hv
  let S := {x : ℝ | 0 < Z (r+k) t x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_supportZ _ _)
  let a (i : ℕ) := (prefixSurvivors k r i t).indicator (fun x => z^(supportCount k t x))
  have ha (i : ℕ) : Integrable (a i) := (integrable_indicator_iff
    (measurableSet_prefixSurvivors _ _ _ _)).mpr (prefix_integrableOn _ _ _ ht hz hz')
  have hg := integrable_survivalTransform k ht hz hz'
  have hfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono (Z_pos_subset _ ht)) measure_Icc_lt_top).ne
  have hSi : Integrable (S.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin)
  calc
    hit t (r+k) = ∫ x, S.indicator (fun _ => (1:ℝ)) x := by
      rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
      exact (volume_Z_pos _ ht).symm
    _ ≤ ∫ x, (1-z^(supportCount k t x)) + ∑ i ∈ Finset.range (4^k), a i x := by
      apply integral_mono hSi (hg.add (integrable_finsetSum _ fun i _ => ha i))
      intro x
      have hn (i : ℕ) : 0 ≤ a i x := indicator_nonneg (fun _ _ => pow_nonneg hz _) _
      by_cases hx : x ∈ S
      · obtain ⟨i, hi, hx'⟩ := (mem_prefixSurvivors_iff _ _ _ _).mp hx
        have hle := Finset.single_le_sum (f := fun i => a i x) (fun i _ => hn i) hi
        change (prefixSurvivors k r i t).indicator _ x ≤ _ at hle
        rw [indicator_of_mem hx'] at hle
        rw [indicator_of_mem hx]
        change (1:ℝ) ≤ (1-z^_) + _
        linarith only [hle]
      · rw [indicator_of_notMem hx]
        exact add_nonneg (sub_nonneg.mpr (pow_le_one₀ hz hz')) (Finset.sum_nonneg fun i _ => hn i)
    _ = _ := by
      rw [integral_add hg (integrable_finsetSum _ fun i _ => ha i),
        integral_finsetSum _ (fun i _ => ha i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => integral_indicator (measurableSet_prefixSurvivors _ _ _ _)

/-- The main term is bounded by the smoothed hit, uniformly in the integer count. -/
theorem support_geometric_charge (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1-z) * m * z^m ≤ 1-z^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right ih hz
    rw [Nat.cast_succ, pow_succ]
    have hpow : z^m*z ≤ 1 := (pow_succ z m) ▸ (show z^(m+1) ≤ 1 from pow_le_one₀ hz hz')
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hpow)]

/-- Across a wall, the weight of the words whose interiors cross it absorbs the jump. -/
theorem support_wall_charge (l m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ((min l m : ℕ) : ℝ) * |z^l-z^m| ≤ |(l:ℝ)-m| := by
  wlog hle : l ≤ m generalizing l m
  · simpa only [min_comm, abs_sub_comm] using this m l (le_of_not_ge hle)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [min_eq_left (Nat.le_add_right _ _), abs_of_nonneg (sub_nonneg.mpr
    (pow_le_pow_of_le_one hz hz' (Nat.le_add_right _ _))), Nat.cast_add,
    abs_of_nonpos (by linarith only [Nat.cast_nonneg (α:=ℝ) d] : (l:ℝ) - (l+d) ≤ 0)]
  have hb := support_geometric_charge l hz hz'
  clear hle
  have hc : (1-z^d) ≤ d*(1-z) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [ih, mul_nonneg (sub_nonneg.mpr ((show z^d ≤ 1 from pow_le_one₀ hz hz'))) (sub_nonneg.mpr hz')]
  rw [pow_add]
  have h0 := mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (pow_nonneg hz l))
  have h1 := mul_le_mul_of_nonneg_left (hb.trans (sub_le_self _ (pow_nonneg hz l))) (Nat.cast_nonneg (α:=ℝ) d)
  nlinarith only [h0,h1]

namespace SupportWalls

variable {ι : Type*}

/-- All distinct endpoints, with coincident endpoints collected only for traversing walls. -/
def walls (W : Finset ι) (a b : ι → ℝ) := W.image a ∪ W.image b

def rightCount (W : Finset ι) (a b : ι → ℝ) (x : ℝ) : ℕ :=
  ∑ i ∈ W, if a i ≤ x ∧ x < b i then 1 else 0

def leftCount (W : Finset ι) (a b : ι → ℝ) (x : ℝ) : ℕ :=
  ∑ i ∈ W, if a i < x ∧ x ≤ b i then 1 else 0

def crossCount (W : Finset ι) (a b : ι → ℝ) (x : ℝ) : ℕ :=
  ∑ i ∈ W, if a i < x ∧ x < b i then 1 else 0

private def endpointCount (W : Finset ι) (a : ι → ℝ) (x : ℝ) : ℕ :=
  ∑ i ∈ W, if a i = x then 1 else 0

private theorem count_split (W : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ W, a i < b i)
    (x : ℝ) :
    rightCount W a b x = crossCount W a b x + endpointCount W a x ∧
    leftCount W a b x = crossCount W a b x + endpointCount W b x := by
  constructor <;> simp only [rightCount, leftCount, crossCount, endpointCount] <;>
    rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    have h := hab i hi <;> split_ifs <;> simp_all <;> grind

private theorem sum_endpointCount (W : Finset ι) (a : ι → ℝ) (E : Finset ℝ)
    (hE : ∀ i ∈ W, a i ∈ E) : ∑ x ∈ E, endpointCount W a x = W.card := by
  unfold endpointCount
  rw [Finset.sum_comm]
  simp [eq_comm, Finset.filter_eq_self.mpr hE]

def jump (W : Finset ι) (a b : ι → ℝ) (z x : ℝ) :=
  z^(rightCount W a b x) - z^(leftCount W a b x)

/-- The total variation summed over the interiors of every labeled interval is at
most twice the number of words, uniformly in the generating parameter. -/
theorem crossing_variation (W : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ W, a i < b i)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ x ∈ walls W a b, (crossCount W a b x : ℝ) * |jump W a b z x|) ≤ 2 * W.card := by
  classical
  let E := walls W a b
  have hsum (e : ι → ℝ) (he : ∀ i ∈ W, e i ∈ E) :
      ∑ x ∈ E, (endpointCount W e x : ℝ) = W.card := by
    exact_mod_cast sum_endpointCount W e E he
  have ha := hsum a fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have hb := hsum b fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  change (∑ x ∈ E, _) ≤ _
  calc
    _ ≤ ∑ x ∈ E, ((endpointCount W a x : ℝ) + endpointCount W b x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨hR,hL⟩ := count_split W a b hab x
      have hc : crossCount W a b x ≤ min (rightCount W a b x) (leftCount W a b x) := by
        rw [hR,hL]; omega
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (abs_nonneg _)).trans
        ((support_wall_charge _ _ hz hz').trans ?_)
      rw [hR,hL, Nat.cast_add, Nat.cast_add, abs_le]
      constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) (endpointCount W a x),
        Nat.cast_nonneg (α:=ℝ) (endpointCount W b x)]
    _ = _ := by rw [Finset.sum_add_distrib,ha,hb]; ring

/-- If there is no wall in the open gap, the counts at its two facing sides coincide. -/
theorem count_on_gap (W : Finset ι) (a b : ι → ℝ) {u v : ℝ} (huv : u < v)
    (hgap : ∀ w ∈ walls W a b, u < w → v ≤ w) :
    rightCount W a b u = leftCount W a b v := by
  apply Finset.sum_congr rfl
  intro i hi
  have h1 := hgap (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  have h2 := hgap (b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  split_ifs <;> grind

/-- A finite right-continuous step function is its starting value plus its jumps.
The left endpoint is excluded so its jump is never charged to the interval. -/
theorem power_eq_sum_jumps (W : Finset ι) (a b : ι → ℝ) (z : ℝ) {u x : ℝ} (hux : u ≤ x) :
    z^(rightCount W a b x) = z^(rightCount W a b u) +
      ∑ w ∈ (walls W a b).filter (fun w => u < w ∧ w ≤ x), jump W a b z w := by
  classical
  let E := walls W a b
  suffices h : ∀ (F : Finset ℝ) (x : ℝ), u ≤ x →
      F = E.filter (fun w => u < w ∧ w ≤ x) →
      z^(rightCount W a b x) = z^(rightCount W a b u) + ∑ w ∈ F, jump W a b z w by
    exact h _ _ hux rfl
  intro F
  induction F using Finset.strongInductionOn
  rename_i F ih
  ·
    intro x hux hF
    have stable {q : ℝ} (hqx : q ≤ x) (hn : ∀ w ∈ E, q < w → x < w) :
        rightCount W a b x = rightCount W a b q := by
      apply Finset.sum_congr rfl
      intro i hi
      have h1 := hn (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      have h2 := hn (b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
      split_ifs <;> grind
    by_cases hne : F.Nonempty
    · let v := F.max' hne
      have hv : v ∈ F := Finset.max'_mem _ hne
      have hvm := hv
      rw [hF] at hvm
      obtain ⟨hvE,huv,hvx⟩ := Finset.mem_filter.mp hvm
      have hstab := stable hvx (fun w hw hvw => by
        by_contra! hle
        have hm : w ∈ F := hF ▸ Finset.mem_filter.mpr ⟨hw,huv.trans hvw,hle⟩
        exact hvw.not_ge (Finset.le_max' _ _ hm))
      let G := F.erase v
      let q := (insert u G).max' (Finset.insert_nonempty _ _)
      have huq : u ≤ q := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      have hq : q ∈ insert u G := Finset.max'_mem _ _
      have hqv : q < v := by
        rcases Finset.mem_insert.mp hq with he | hm
        · simpa only [he] using huv
        · obtain ⟨hne',hmem⟩ := Finset.mem_erase.mp hm
          exact lt_of_le_of_ne (Finset.le_max' _ _ hmem) hne'
      have hG : G = E.filter (fun w => u < w ∧ w ≤ q) := by
        ext w
        constructor
        · intro hw
          have hw' := (Finset.mem_erase.mp hw).2
          rw [hF] at hw'
          obtain ⟨hE,hu,_⟩ := Finset.mem_filter.mp hw'
          exact Finset.mem_filter.mpr ⟨hE,hu,Finset.le_max' _ _ (Finset.mem_insert_of_mem hw)⟩
        · intro hw
          obtain ⟨hE,hu,hwq⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨(hwq.trans_lt hqv).ne, hF ▸
            Finset.mem_filter.mpr ⟨hE,hu,hwq.trans (hqv.le.trans hvx)⟩⟩
      have hgap : rightCount W a b q = leftCount W a b v :=
        count_on_gap W a b hqv (fun w hw hqw => by
          by_contra! hwv
          have hwG : w ∈ G := Finset.mem_erase.mpr ⟨hwv.ne, hF ▸
            Finset.mem_filter.mpr ⟨hw,huq.trans_lt hqw,hwv.le.trans hvx⟩⟩
          exact hqw.not_ge (Finset.le_max' _ _ (Finset.mem_insert_of_mem hwG)))
      have hr := ih G (Finset.erase_ssubset hv) q huq hG
      rw [← Finset.sum_erase_add _ _ hv, hstab]
      change _ = _ + ((∑ w ∈ G, jump W a b z w) + _)
      unfold jump at hr ⊢
      rw [← hgap]
      linarith only [hr]
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [h0, Finset.sum_empty, add_zero]
      exact congrArg (fun m : ℕ => z^m) (stable hux fun w hw huw => by
        by_contra! hwx
        exact hne ⟨w,hF ▸ Finset.mem_filter.mpr ⟨hw,huw,hwx⟩⟩)

/-- The exact integration-by-parts identity on a subset of a given prefix.
Endpoints have zero volume, so only walls strictly inside this prefix occur. -/
theorem integral_power (W : Finset ι) (a b : ι → ℝ) (z u v : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc u v) :
    (∫ x in S, z^(rightCount W a b x)) = volume.real S * z^(rightCount W a b u) +
      ∑ w ∈ (walls W a b).filter (fun w => u < w ∧ w < v),
        volume.real (S ∩ Ici w) * jump W a b z w := by
  classical
  let E := (walls W a b).filter (fun w => u < w ∧ w < v)
  let J (w : ℝ) := (Ici w).indicator (fun _ => jump W a b z w)
  have hfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) measure_Icc_lt_top).ne
  have hJ (w : ℝ) : IntegrableOn (J w) S :=
    ((integrableOn_const (C := jump W a b z w) hfin).indicator measurableSet_Ici)
  calc
    _ = ∫ x in S, z^(rightCount W a b u) + ∑ w ∈ E, J w x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hS, Measure.ae_ne (volume.restrict S) v] with x hx hxv
      have hu := (hsub hx).1
      have hv := lt_of_le_of_ne (hsub hx).2 hxv
      rw [power_eq_sum_jumps W a b z hu]
      congr 1
      simp only [E, J, Finset.sum_filter, Set.indicator, Set.mem_Ici]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> grind
    _ = _ := by
      rw [integral_add (integrableOn_const hfin) (integrable_finsetSum _ fun w _ => hJ w),
        setIntegral_const, smul_eq_mul, integral_finsetSum _ (fun w _ => hJ w)]
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [J]
      rw [setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]

/-- Interval discrepancy tested by the power of the multiplicity. Each wall incurs
one error for each original prefix whose interior crosses it. -/
theorem transfer (W : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ W, a i < b i)
    {z P ε : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hε : 0 ≤ ε) (S : ι → Set ℝ)
    (hS : ∀ i ∈ W, MeasurableSet (S i)) (hsub : ∀ i ∈ W, S i ⊆ Icc (a i) (b i))
    (hmass : ∀ i ∈ W, volume.real (S i) = P * volume.real (Icc (a i) (b i)))
    (hflat : ∀ i ∈ W, ∀ w, a i < w → w < b i →
      |volume.real (S i ∩ Ici w) - P * volume.real (Icc (a i) (b i) ∩ Ici w)| ≤ ε) :
    (∑ i ∈ W, ∫ x in S i, z^(rightCount W a b x)) ≤
      P * (∑ i ∈ W, ∫ x in Icc (a i) (b i), z^(rightCount W a b x)) + 2 * W.card * ε := by
  classical
  let E := walls W a b
  let T i := E.filter (fun w => a i < w ∧ w < b i)
  let A i := ∫ x in S i, z^(rightCount W a b x)
  let B i := ∫ x in Icc (a i) (b i), z^(rightCount W a b x)
  have hi (i : ι) (hi : i ∈ W) : A i - P*B i ≤ (∑ w ∈ T i, |jump W a b z w|) * ε := by
    dsimp only [A,B]
    rw [integral_power W a b z (a i) (b i) (hS _ hi) (hsub _ hi),
      integral_power W a b z (a i) (b i) measurableSet_Icc Subset.rfl, hmass _ hi,
      mul_add, Finset.mul_sum, Finset.sum_mul]
    rw [show P * volume.real (Icc (a i) (b i)) * z ^ rightCount W a b (a i) =
      P * (volume.real (Icc (a i) (b i)) * z ^ rightCount W a b (a i)) by ring,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro w hw
    have hh := (Finset.mem_filter.mp hw).2
    have he := hflat i hi w hh.1 hh.2
    calc
      _ = (volume.real (S i ∩ Ici w) - P * volume.real (Icc (a i) (b i) ∩ Ici w)) *
          jump W a b z w := by ring
      _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul, mul_comm]; gcongr)
  have htot : ∑ i ∈ W, ∑ w ∈ T i, |jump W a b z w| =
      ∑ w ∈ E, (crossCount W a b w : ℝ) * |jump W a b z w| := by
    simp only [T, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp only [crossCount, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hall := Finset.sum_le_sum hi
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htot] at hall
  have hvar := mul_le_mul_of_nonneg_right (crossing_variation W a b hab hz hz') hε
  change (∑ i ∈ W, A i) ≤ P * ∑ i ∈ W, B i + _
  linarith only [hall,hvar]

end SupportWalls
/-- Uniform discrepancy on normalized terminal intervals. This is the subfamily of (3)
actually used in the support-transfer proof. The absolute discrepancy ε includes P_r. -/
def SupportTailFlat (r : ℕ) (t ε : ℝ) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1,
    |volume.real ({y : ℝ | 0 < Z r t y} ∩ Icc u 1) - hit t r * (1-u)| ≤ ε

private theorem scaled_preimage_length (k : ℕ) (a : ℝ) (B : Set ℝ) :
    volume.real ((fun x : ℝ => 4^k * (x-a)) ⁻¹' B) = ((4:ℝ)^k)⁻¹ * volume.real B := by
  have he : (fun x : ℝ => 4^k * (x-a)) ⁻¹' B =
    (fun x : ℝ => -a+x) ⁻¹' ((fun y : ℝ => 4^k*y) ⁻¹' B) := by
    ext x; simp [sub_eq_neg_add]
  rw [he, Measure.real, measure_preimage_add, Real.volume_preimage_mul_left (by positivity),
    ENNReal.toReal_mul, abs_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem SupportTailFlat.prefix {r : ℕ} {t ε : ℝ} (hflat : SupportTailFlat r t ε)
    (ht : 0 ≤ t) (k i : ℕ) {w : ℝ} (hl : prefixStart k i t < w)
    (hr : w < prefixStart k i t + ((4:ℝ)^k)⁻¹) :
    |volume.real (prefixSurvivors k r i t ∩ Ici w) -
      hit t r * volume.real (wordHull k i t ∩ Ici w)| ≤ ((4:ℝ)^k)⁻¹ * ε := by
  let A := prefixStart k i t
  let M : ℝ := 4^k
  let u := M * (w-A)
  have hM : 0 < M := by unfold M; positivity
  have hM' := inv_pos.mpr hM
  have hu : u ∈ Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg hM.le (sub_nonneg.mpr hl.le), ?_⟩
    apply (le_div_iff₀' hM).mp
    rw [one_div]
    change w < A + M⁻¹ at hr
    linarith only [hr]
  have hS : prefixSurvivors k r i t ∩ Ici w =
      (fun x : ℝ => 4^k * (x-A)) ⁻¹' ({y : ℝ | 0 < Z r t y} ∩ Icc u 1) := by
    ext x
    change (0 < Z r t (M*(x-A)) ∧ w ≤ x) ↔
      0 < Z r t (M*(x-A)) ∧ u ≤ M*(x-A) ∧ M*(x-A) ≤ 1
    constructor
    · rintro ⟨hz,hw⟩
      exact ⟨hz,mul_le_mul_of_nonneg_left (sub_le_sub_right hw _) hM.le, (Z_pos_subset r ht hz).2⟩
    · rintro ⟨hz,hw,_⟩
      have hdiff : w-A ≤ x-A := (mul_le_mul_iff_right₀ hM).mp hw
      exact ⟨hz,by linarith only [hdiff]⟩
  have hH : wordHull k i t ∩ Ici w = Icc w (A + M⁻¹) := by
    ext x
    change ((A ≤ x ∧ x ≤ A+M⁻¹) ∧ w ≤ x) ↔ (w ≤ x ∧ x ≤ A+M⁻¹)
    grind
  rw [hS, scaled_preimage_length, hH, Real.volume_real_Icc_of_le hr.le]
  have hlen : A+M⁻¹-w = M⁻¹*(1-u) := by
    dsimp [u]; field_simp; ring
  rw [hlen]
  change |M⁻¹ * _ - _ * (M⁻¹ * _)| ≤ M⁻¹ * ε
  rw [mul_left_comm (hit t r), ← mul_sub, abs_mul, abs_of_pos hM']
  exact mul_le_mul_of_nonneg_left (hflat _ hu) hM'.le

private theorem supportCount_right_ae (k : ℕ) (t : ℝ) :
    ∀ᵐ x : ℝ ∂volume, supportCount k t x = SupportWalls.rightCount (Finset.range (4^k))
      (fun i => prefixStart k i t) (fun i => prefixStart k i t + ((4:ℝ)^k)⁻¹) x := by
  classical
  let E := (Finset.range (4^k)).image (fun i => prefixStart k i t + ((4:ℝ)^k)⁻¹)
  filter_upwards [E.finite_toSet.countable.ae_notMem (volume : Measure ℝ)] with x hx
  apply Finset.sum_congr rfl
  intro i hi
  have hne : x ≠ prefixStart k i t + ((4:ℝ)^k)⁻¹ := by
    rintro rfl
    exact hx (Finset.mem_image_of_mem _ hi)
  simp only [wordHull, Set.indicator, mem_Icc, le_iff_lt_or_eq, hne, or_false]

private theorem power_on_hull_integrable (k i : ℕ) {t z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    IntegrableOn (fun x : ℝ => z^(supportCount k t x)) (wordHull k i t) := by
  have hm := (measurable_of_countable (f := fun m : ℕ => z^m)).comp (measurable_supportCount k t)
  apply (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mono' hm.aestronglyMeasurable
  filter_upwards with x
  change ‖z ^ supportCount k t x‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz _)]
  exact pow_le_one₀ hz hz'

theorem sum_hull_power_le (k : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (hv' : v ≤ 1) :
    (∑ i ∈ Finset.range (4^k), ∫ x in wordHull k i t, (1-v)^(supportCount k t x)) ≤
      survivalTransform k t v / v := by
  classical
  let z := 1-v
  have hz : 0 ≤ z := sub_nonneg.mpr hv'
  have hz' : z ≤ 1 := sub_le_self _ hv.le
  let W := Finset.range (4^k)
  let g (i : ℕ) := (wordHull k i t).indicator (fun x => z^(supportCount k t x))
  have hg (i : ℕ) : Integrable (g i) := (integrable_indicator_iff measurableSet_Icc).mpr
    (power_on_hull_integrable _ _ hz hz')
  have hs : (∑ i ∈ W, ∫ x in wordHull k i t, z^(supportCount k t x)) =
      ∫ x : ℝ, ∑ i ∈ W, g i x := by
    rw [integral_finsetSum _ fun i _ => hg i]
    exact Finset.sum_congr rfl fun _ _ => (integral_indicator measurableSet_Icc).symm
  apply (le_div_iff₀ hv).mpr
  change (∑ i ∈ W, ∫ x in wordHull k i t, z^(supportCount k t x)) * v ≤ _
  rw [hs, ← integral_mul_const]
  apply integral_mono ((integrable_finsetSum _ fun i _ => hg i).mul_const _)
    (integrable_survivalTransform k ht hz hz')
  intro x
  have he : ∑ i ∈ W, g i x = (supportCount k t x : ℝ) * z^(supportCount k t x) := by
    conv_rhs => lhs; unfold supportCount; rw [Nat.cast_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : x ∈ wordHull k i t <;> simp [g,hh]
  change (∑ i ∈ W, g i x) * v ≤ 1-z^_
  rw [he]
  have hb := support_geometric_charge (supportCount k t x) hz hz'
  have hzv : 1-z = v := by dsimp [z]; ring
  rw [hzv] at hb
  linarith only [hb]

/-- Support-transfer (4), for actual normalized support and actual natural multiplicity.
Interval flatness is needed only for tails of the depth-r support. The resulting
error is exactly twice the absolute interval discrepancy, independent of k and v. -/
theorem hit_le_survivalTransform_of_flat {r : ℕ} {t v ε : ℝ} (k : ℕ)
    (ht : 0 ≤ t) (hv : 0 < v) (hv' : v ≤ 1) (hε : 0 ≤ ε) (hflat : SupportTailFlat r t ε) :
    hit t (r+k) ≤ min (hit t r)
      (survivalTransform k t v + hit t r * (survivalTransform k t v / v) + 2*ε) := by
  classical
  refine le_min (hit_antitone ht (Nat.le_add_right _ _)) ?_
  let W := Finset.range (4^k)
  let a i := prefixStart k i t
  let d : ℝ := ((4:ℝ)^k)⁻¹
  let b i := a i + d
  let S i := prefixSurvivors k r i t
  let z := 1-v
  have hd : 0 < d := by unfold d; positivity
  have hz : 0 ≤ z := sub_nonneg.mpr hv'
  have hz' : z ≤ 1 := sub_le_self _ hv.le
  have hab (i : ℕ) : a i < b i := lt_add_of_pos_right _ hd
  have hmass (i : ℕ) : volume.real (S i) = hit t r * volume.real (Icc (a i) (b i)) := by
    rw [Real.volume_real_Icc_of_le (hab i).le, prefixSurvivors_length k r i ht]
    dsimp [b, d]; ring
  have h := SupportWalls.transfer W a b (fun i _ => hab i) hz hz' (mul_nonneg hd.le hε) S
    (fun i _ => measurableSet_prefixSurvivors _ _ _ _) (fun i _ => prefixSurvivors_subset _ _ _ ht)
    (fun i _ => hmass i) (fun i _ _ hl hr => hflat.prefix ht k i hl hr)
  have he (B : Set ℝ) : (∫ x in B, z^(SupportWalls.rightCount W a b x)) =
      ∫ x in B, z^(supportCount k t x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (supportCount_right_ae k t)] with x hx
    exact congrArg (fun m : ℕ => z^m) hx.symm
  simp_rw [he] at h
  have hcard : (W.card : ℝ) * d = 1 := by
    simp [W,d]
  have heps : 2*W.card * (d*ε) = 2*ε := by linear_combination 2*ε*hcard
  rw [heps] at h
  have hmain := mul_le_mul_of_nonneg_left (sum_hull_power_le k ht hv hv') (hit_nonneg ht r)
  have hsplit := hit_prefix_split k r ht hv.le hv'
  change (∑ i ∈ W, ∫ x in S i, z^(supportCount k t x)) ≤
    hit t r * (∑ i ∈ W, ∫ x in wordHull k i t, z^(supportCount k t x)) + 2*ε at h
  linarith only [h, hmain, hsplit]


/-- The actual smoothed hit lies below survival and equals it at parameter one. -/
theorem survivalTransform_le_hit (k : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    survivalTransform k t v ≤ hit t k := by
  let S := {x : ℝ | 0 < Z k t x}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (measurable_supportZ _ _)
  have hfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono (Z_pos_subset _ ht)) measure_Icc_lt_top).ne
  have hS : Integrable (S.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  have he : hit t k = ∫ x, S.indicator (fun _ => (1:ℝ)) x := by
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
    exact (volume_Z_pos k ht).symm
  rw [he]
  apply integral_mono (integrable_survivalTransform k ht (sub_nonneg.mpr hv') (sub_le_self _ hv)) hS
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hv') _)
  · have hzero := le_antisymm (not_lt.mp hx) (Z_nonneg k t x)
    have hc : supportCount k t x = 0 := by exact_mod_cast (supportCount_cast k t x).trans hzero
    simp [hc, hx]

theorem survivalTransform_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    survivalTransform k t 1 = hit t k := by
  let S := {x : ℝ | 0 < Z k t x}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (measurable_supportZ _ _)
  have he : hit t k = ∫ x, S.indicator (fun _ => (1:ℝ)) x := by
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
    exact (volume_Z_pos k ht).symm
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hc : supportCount k t x = 0
  · have hz : Z k t x = 0 := by rw [← supportCount_cast, hc]; norm_num
    simp [S,hz,hc]
  · have hpos : 0 < Z k t x := by
      rw [← supportCount_cast]; exact_mod_cast Nat.pos_of_ne_zero hc
    simp [S,hpos,hc]

end Favard
