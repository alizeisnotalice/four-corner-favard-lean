import Favard.LaggedEarlyBins
import Favard.LaggedRunMeshBasic

/-! Full angular mesh bins for the early-history event in the first gap. -/

noncomputable section
open MeasureTheory Set
namespace Favard

theorem laggedAngle_eq (t : ℝ) : laggedAngle t = 1/(1+4*t) := rfl

abbrev laggedEarlyMeshLow : ℝ := 157969/632013
abbrev laggedEarlyMeshHigh : ℝ := 19751/78987

def laggedEarlyMeshWidth : ℝ :=
  (laggedEarlyMeshHigh-laggedEarlyMeshLow)*2049/2048

def laggedEarlyMeshStart : ℝ := laggedEarlyMeshHigh-laggedEarlyMeshWidth

private theorem laggedEarlyMeshLow_eq :
    laggedEarlyMeshLow = laggedEarlyMeshStart + laggedEarlyMeshWidth/2049 := by
  unfold laggedEarlyMeshStart laggedEarlyMeshWidth
  ring

theorem laggedEarlyMeshWidth_pos : 0 < laggedEarlyMeshWidth := by
  norm_num [laggedEarlyMeshWidth]

theorem laggedEarlyMeshWidth_le : laggedEarlyMeshWidth ≤ 1/2048 := by
  norm_num [laggedEarlyMeshWidth]

def laggedEarlyMeshPoint (m i : ℕ) : ℝ :=
  laggedEarlyMeshStart + (i:ℝ)*(laggedEarlyMeshWidth/(4:ℝ)^m)

def laggedEarlyMeshBin (m i : ℕ) : Set ℝ :=
  Ioc (laggedEarlyMeshPoint m i) (laggedEarlyMeshPoint m (i+1))

@[simp] theorem laggedEarlyMeshBin_eq (m i : ℕ) :
    laggedEarlyMeshBin m i = laggedMeshBin laggedEarlyMeshStart laggedEarlyMeshWidth m i := by
  simp [laggedEarlyMeshBin, laggedMeshBin, laggedEarlyMeshPoint, laggedMeshWidth, Nat.cast_succ]

private theorem laggedEarlyMeshPoint_mono (m : ℕ) :
    StrictMono (laggedEarlyMeshPoint m) := by
  intro i j hij
  unfold laggedEarlyMeshPoint
  gcongr
  exact laggedMeshWidth_pos laggedEarlyMeshWidth_pos m

private theorem laggedEarlyMeshPoint_end (m : ℕ) :
    laggedEarlyMeshPoint m (4^m) = laggedEarlyMeshHigh := by
  unfold laggedEarlyMeshPoint laggedEarlyMeshStart
  push_cast
  have hp : (4:ℝ)^m ≠ 0 := by positivity
  field_simp
  ring

theorem laggedEarlyMeshBin_walls {m i : ℕ} (hi : i < 4^m) {z : ℝ}
    (hz : z ∈ laggedEarlyMeshBin m i) :
    3*z ∈ Icc (13821/18432:ℝ) (13827/18432) := by
  have hleft : laggedEarlyMeshStart ≤ laggedEarlyMeshPoint m i := by
    unfold laggedEarlyMeshPoint
    have : 0 ≤ (i:ℝ)*(laggedEarlyMeshWidth/(4:ℝ)^m) := by
      have := laggedEarlyMeshWidth_pos
      positivity
    linarith only [this]
  have hright := (laggedEarlyMeshPoint_mono m).monotone (Nat.succ_le_of_lt hi)
  change laggedEarlyMeshPoint m (i+1) ≤ laggedEarlyMeshPoint m (4^m) at hright
  rw [laggedEarlyMeshPoint_end] at hright
  have hl : (13821/18432:ℝ) ≤ 3*laggedEarlyMeshStart := by
    norm_num [laggedEarlyMeshStart, laggedEarlyMeshWidth]
  have hr : 3*laggedEarlyMeshHigh ≤ (13827/18432:ℝ) := by norm_num
  have hzH : z ≤ laggedEarlyMeshHigh := hz.2.trans hright
  exact ⟨by linarith only [hl,hleft,hz.1],(mul_le_mul_of_nonneg_left hzH (by norm_num : (0:ℝ) ≤ 3)).trans hr⟩

private theorem laggedEarlyMeshBin_diameter {m i : ℕ} {z y : ℝ}
    (hz : z ∈ laggedEarlyMeshBin m i) (hy : y ∈ laggedEarlyMeshBin m i) :
    |z-y| ≤ 1/((4:ℝ)^m*2048) := by
  have hw := laggedEarlyMeshWidth_le
  rw [laggedEarlyMeshBin_eq] at hz hy
  refine (laggedMeshBin_diameter laggedEarlyMeshWidth_pos m i z hz y hy).trans ?_
  have hp : 0 < (4:ℝ)^m := by positivity
  unfold laggedMeshWidth
  rw [mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right hw hp.le

private theorem laggedAngle_anti {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    laggedAngle u ≤ laggedAngle t := by
  simp only [laggedAngle_eq]
  apply one_div_le_one_div_of_le (by linarith only [ht])
  linarith only [htu]

private theorem laggedAngle_left : laggedAngle laggedFirstGapLeft = laggedEarlyMeshHigh := by
  norm_num [laggedAngle_eq]

private theorem laggedAngle_right : laggedAngle laggedFirstGapRight = laggedEarlyMeshLow := by
  norm_num [laggedAngle_eq]

private theorem laggedAngle_mem_Ioc {t : ℝ} (ht : t ∈ Ioc laggedFirstGapLeft laggedFirstGapRight) :
    laggedAngle t ∈ Ioc laggedEarlyMeshStart laggedEarlyMeshHigh := by
  have ha : 0 ≤ laggedFirstGapLeft := by norm_num
  have hL : laggedEarlyMeshLow ≤ laggedAngle t := by
    rw [← laggedAngle_right]
    exact laggedAngle_anti (ha.trans ht.1.le) ht.2
  have hH : laggedAngle t ≤ laggedEarlyMeshHigh := by
    rw [← laggedAngle_left]
    exact laggedAngle_anti ha ht.1.le
  refine ⟨?_, hH⟩
  rw [laggedEarlyMeshLow_eq] at hL
  have hc := laggedEarlyMeshWidth_pos
  linarith only [hL,hc]

def laggedEarlyMeshPreimage (m i : ℕ) : Set ℝ :=
  Ioc laggedFirstGapLeft laggedFirstGapRight ∩ laggedAngle ⁻¹' laggedEarlyMeshBin m i

private theorem laggedEarlyMeshPreimage_measurable (m i : ℕ) :
    MeasurableSet (laggedEarlyMeshPreimage m i) := by
  have hφ : Measurable laggedAngle := by
    unfold laggedAngle
    fun_prop
  exact measurableSet_Ioc.inter (hφ measurableSet_Ioc)

private theorem laggedEarlyMeshPreimage_cover (m : ℕ) :
    Ioc laggedFirstGapLeft laggedFirstGapRight ⊆
      ⋃ i : Fin (4^m), laggedEarlyMeshPreimage m i := by
  intro t ht
  have hz := laggedAngle_mem_Ioc ht
  have hu := Ioc_subset_biUnion_Ioc (4^m) (laggedEarlyMeshPoint m)
  rw [laggedEarlyMeshPoint_end] at hu
  have h0 : laggedEarlyMeshPoint m 0 = laggedEarlyMeshStart := by simp [laggedEarlyMeshPoint]
  rw [h0] at hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hu hz)
  obtain ⟨him,hi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,Finset.mem_range.mp him⟩, ht, hi⟩

/-- The lower J1 endpoint in the angle variable never coincides with a mesh wall. -/
private theorem laggedEarlyMesh_nat_lt (m k : ℕ) (h : 4^m ≤ k*2049) :
    4^m+1 ≤ k*2049 := by
  have hmod (m : ℕ) : 4^m % 3 = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ,Nat.mul_mod,ih]
  by_contra! hn
  have he : 4^m = k*2049 := by omega
  have hbad := hmod m
  rw [he,Nat.mul_mod] at hbad
  simp at hbad

private theorem laggedEarlyMesh_clip {m i : ℕ}
    {z : ℝ} (hz : z ∈ laggedEarlyMeshBin m i) (hl : laggedEarlyMeshLow ≤ z) :
    laggedEarlyMeshWidth/(4:ℝ)^m/2049 ≤
      laggedEarlyMeshPoint m (i+1) - max laggedEarlyMeshLow (laggedEarlyMeshPoint m i) := by
  let δ := laggedEarlyMeshWidth/(4:ℝ)^m
  have hc := laggedEarlyMeshWidth_pos
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmul : laggedEarlyMeshWidth = ((4^m:ℕ):ℝ)*δ := by
    push_cast
    dsimp [δ]
    field_simp
  have hL : laggedEarlyMeshLow = laggedEarlyMeshStart+(((4^m:ℕ):ℝ)/2049)*δ := by
    rw [laggedEarlyMeshLow_eq, hmul]
    ring
  have hupper : laggedEarlyMeshLow ≤ laggedEarlyMeshPoint m (i+1) := hl.trans hz.2
  rw [hL] at hupper
  change laggedEarlyMeshStart + ((↑(4^m:ℕ):ℝ)/2049)*δ ≤
    laggedEarlyMeshStart + ((↑(i+1:ℕ):ℝ))*δ at hupper
  have hcast : ((4^m:ℕ):ℝ)/2049 ≤ ((i+1:ℕ):ℝ) :=
    le_of_mul_le_mul_right (le_of_add_le_add_left hupper) hδ
  have hnat : 4^m ≤ (i+1)*2049 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℝ) < 2049)).mp hcast
  have hint : (↑(4^m:ℕ):ℝ)+1 ≤ (↑(i+1:ℕ):ℝ)*2049 := by
    exact_mod_cast laggedEarlyMesh_nat_lt m (i+1) hnat
  have hspace : ((↑(4^m:ℕ):ℝ)/2049)+1/2049 ≤ (↑(i+1:ℕ):ℝ) := by linarith only [hint]
  have hspace' := mul_le_mul_of_nonneg_right hspace hδ.le
  have hmax : max laggedEarlyMeshLow (laggedEarlyMeshPoint m i) ≤
      laggedEarlyMeshPoint m (i+1)-δ/2049 := by
    apply max_le
    · rw [hL]
      change _ ≤ laggedEarlyMeshStart + (↑(i+1:ℕ):ℝ)*δ - δ/2049
      linarith only [hspace']
    · change laggedEarlyMeshStart + (i:ℝ)*δ ≤
        laggedEarlyMeshStart + (↑(i+1:ℕ):ℝ)*δ - δ/2049
      push_cast
      linarith only [hδ]
  change δ/2049 ≤ _
  linarith only [hmax]

private def laggedEarlyMeshInv (z : ℝ) : ℝ := (1/z-1)/4

private theorem laggedEarlyMeshInv_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    laggedEarlyMeshInv y ≤ laggedEarlyMeshInv x := by
  have h := one_div_le_one_div_of_le hx hxy
  unfold laggedEarlyMeshInv
  linarith only [h]

private theorem laggedAngle_strictAnti {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) :
    laggedAngle u < laggedAngle t := by
  simp only [laggedAngle_eq]
  apply one_div_lt_one_div_of_lt (by linarith only [ht])
  linarith only [htu]

private theorem laggedAngle_inv (z : ℝ) :
    laggedAngle (laggedEarlyMeshInv z) = z := by
  rw [laggedAngle_eq]
  unfold laggedEarlyMeshInv
  rw [show 1+4*((1/z-1)/4) = 1/z by ring, one_div_one_div]

private theorem laggedEarlyMeshInv_length {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1/2) :
    y-x ≤ laggedEarlyMeshInv x-laggedEarlyMeshInv y := by
  have hx' : x ≤ 1/2 := hxy.trans hy
  have hy' : 0 < y := hx.trans_le hxy
  have hprod : 4*x*y ≤ 1 := by
    have h := mul_le_mul hx' hy hy'.le (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [h]
  have he : (laggedEarlyMeshInv x-laggedEarlyMeshInv y)*(4*x*y) = y-x := by
    unfold laggedEarlyMeshInv
    field_simp [hx.ne', hy'.ne']
    ring
  rw [← he]
  conv_rhs => rw [← mul_one (laggedEarlyMeshInv x-laggedEarlyMeshInv y)]
  exact mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr (laggedEarlyMeshInv_anti hx hxy))

private theorem laggedEarlyMeshPreimage_volume (m : ℕ) (i : Fin (4^m))
    (hne : (laggedEarlyMeshPreimage m i).Nonempty) :
    volume.real (laggedEarlyMeshBin m i) ≤ 2049 *
      (volume.restrict (Ioc laggedFirstGapLeft laggedFirstGapRight)).real
        (laggedEarlyMeshPreimage m i) := by
  obtain ⟨t,htA,htB⟩ := hne
  let x := max laggedEarlyMeshLow (laggedEarlyMeshPoint m i)
  let y := laggedEarlyMeshPoint m ((i:ℕ)+1)
  let δ := laggedEarlyMeshWidth/(4:ℝ)^m
  let μ := volume.restrict (Ioc laggedFirstGapLeft laggedFirstGapRight)
  have hL : laggedEarlyMeshLow ≤ laggedAngle t := by
    rw [← laggedAngle_right]
    have ha : 0 ≤ laggedFirstGapLeft := by norm_num
    exact laggedAngle_anti (ha.trans htA.1.le) htA.2
  have hclip : δ/2049 ≤ y-x := laggedEarlyMesh_clip htB hL
  have hd : 0 < δ := laggedMeshWidth_pos laggedEarlyMeshWidth_pos m
  have hxy : x ≤ y := by linarith only [hclip,hd]
  have hx : 0 < x := (by norm_num : 0 < laggedEarlyMeshLow).trans_le (le_max_left _ _)
  have hyH : y ≤ laggedEarlyMeshHigh := by
    dsimp [y]
    rw [← laggedEarlyMeshPoint_end m]
    exact (laggedEarlyMeshPoint_mono m).monotone (Nat.succ_le_of_lt i.isLt)
  have hy : y ≤ 1/2 := hyH.trans (by norm_num)
  have hy' : 0 < y := hx.trans_le hxy
  have hsect : Ioo (laggedEarlyMeshInv y) (laggedEarlyMeshInv x) ⊆ laggedEarlyMeshPreimage m i := by
    intro u hu
    have hstart : laggedFirstGapLeft ≤ laggedEarlyMeshInv y := by
      have h := laggedEarlyMeshInv_anti hy' hyH
      simpa only [show laggedEarlyMeshInv laggedEarlyMeshHigh = laggedFirstGapLeft by
        norm_num [laggedEarlyMeshInv]] using h
    have hend : laggedEarlyMeshInv x ≤ laggedFirstGapRight := by
      have h := laggedEarlyMeshInv_anti (by norm_num : 0 < laggedEarlyMeshLow)
        (show laggedEarlyMeshLow ≤ x from le_max_left _ _)
      simpa only [show laggedEarlyMeshInv laggedEarlyMeshLow = laggedFirstGapRight by
        norm_num [laggedEarlyMeshInv]] using h
    have hs : 0 ≤ laggedEarlyMeshInv y := (by norm_num : 0 ≤ laggedFirstGapLeft).trans hstart
    have hu' : 0 ≤ u := hs.trans hu.1.le
    refine ⟨⟨hstart.trans_lt hu.1,hu.2.le.trans hend⟩, ?_⟩
    have hφx := laggedAngle_strictAnti hu' hu.2
    have hφy := laggedAngle_anti hs hu.1.le
    rw [laggedAngle_inv x] at hφx
    rw [laggedAngle_inv y] at hφy
    exact ⟨(le_max_right laggedEarlyMeshLow _).trans_lt hφx,hφy⟩
  have hvalue : μ.real (Ioo (laggedEarlyMeshInv y) (laggedEarlyMeshInv x)) =
      laggedEarlyMeshInv x-laggedEarlyMeshInv y := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (hsect.trans inter_subset_left), ← measureReal_def,
      Real.volume_real_Ioo_of_le (laggedEarlyMeshInv_anti hx hxy)]
  have hv : laggedEarlyMeshInv x-laggedEarlyMeshInv y ≤ μ.real (laggedEarlyMeshPreimage m i) := by
    rw [← hvalue]
    exact measureReal_mono hsect
  rw [laggedEarlyMeshBin_eq, laggedMeshBin_volume laggedEarlyMeshWidth_pos]
  have hlen := hclip.trans ((laggedEarlyMeshInv_length hx hxy hy).trans hv)
  change δ ≤ 2049 * μ.real (laggedEarlyMeshPreimage m i)
  calc
    δ ≤ μ.real (laggedEarlyMeshPreimage m i) * 2049 :=
      (div_le_iff₀ (by norm_num : (0:ℝ) < 2049)).mp hlen
    _ = _ := mul_comm _ _

open Classical in
def laggedEarlyMeshSelected (n : ℕ) (w : ℝ) (s : ℕ) : Finset (Fin (4^(laggedEarlyPrefix n w))) :=
  Finset.univ.filter fun i =>
    (laggedEarlyMeshPreimage (laggedEarlyPrefix n w) i ∩ laggedEarlyEvent n w s).Nonempty

theorem laggedEarlyMeshSelected_cover (n : ℕ) (w : ℝ) (s : ℕ) :
    laggedAngle '' laggedEarlyEvent n w s ⊆
      ⋃ i ∈ laggedEarlyMeshSelected n w s, laggedEarlyMeshBin (laggedEarlyPrefix n w) i := by
  classical
  rintro z ⟨t,ht,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (laggedEarlyMeshPreimage_cover _ ht.1)
  have hS : i ∈ laggedEarlyMeshSelected n w s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨t,hi,ht⟩⟩
  exact mem_iUnion₂.mpr ⟨i,hS,hi.2⟩

theorem laggedEarlyMeshSelected_sum (n : ℕ) {w : ℝ} (hw : 0 < w) (s : ℕ) {C : ℝ} {d : ℕ}
    (hC : 0 ≤ C)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT j t^5) ≤
      C*((j:ℝ)+1)^d*laggedHistoryRho^j) :
    (∑ i ∈ laggedEarlyMeshSelected n w s, volume.real (laggedEarlyMeshBin (laggedEarlyPrefix n w) i)) ≤
      (2049*(C*laggedHistoryRho^2*laggedEarlyThresholdFactor^5 +
        (laggedFirstGapRight-laggedFirstGapLeft)))*((n:ℝ)+2)^d*Real.exp (-((s:ℝ)/1000000)*w) := by
  classical
  let m := laggedEarlyPrefix n w
  let μ := volume.restrict (Ioc laggedFirstGapLeft laggedFirstGapRight)
  let bins (i : Fin (4^m)) := laggedEarlyMeshPreimage m i
  let S := laggedEarlyMeshSelected n w s
  let E := laggedEarlyEvent n w s
  have hS : (⋃ i ∈ S, bins i) = laggedBinSaturation bins E := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp ht
      have hhit : (bins i ∩ E).Nonempty := (Finset.mem_filter.mp hi).2
      exact mem_iUnion.mpr ⟨i,by simpa only [ite_eq_left hhit] using ht⟩
    · intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      by_cases hhit : (bins i ∩ E).Nonempty
      · exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhit⟩,
          by simpa only [ite_eq_left hhit] using hi⟩
      · simp [hhit] at hi
  have hdisj : Set.PairwiseDisjoint (↑S) bins := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro t hti htj
    have hti' := hti.2
    have htj' := htj.2
    rw [laggedEarlyMeshBin_eq] at hti' htj'
    exact (Set.disjoint_left.mp (laggedMeshBin_disjoint laggedEarlyMeshWidth_pos m
      (fun h => hij (Fin.ext h)))) hti' htj'
  have hbound := laggedEarly_bin_measure bins n hw s hC hfifth (fun _ => inter_subset_left)
    (fun _ _ ht _ hu => laggedEarlyMeshBin_diameter ht.2 hu.2)
  change (∑ i ∈ S, volume.real (laggedEarlyMeshBin m i)) ≤ _
  calc
    _ ≤ ∑ i ∈ S, 2049*μ.real (bins i) := Finset.sum_le_sum fun i hi =>
      laggedEarlyMeshPreimage_volume m i ((Finset.mem_filter.mp hi).2.mono inter_subset_left)
    _ = 2049 * μ.real (laggedBinSaturation bins E) := by
      rw [← Finset.mul_sum, ← measureReal_biUnion_finset (μ:=μ) hdisj
        (fun i _ => laggedEarlyMeshPreimage_measurable _ _), hS]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring)


theorem laggedEarlyMeshSelected_measure (n : ℕ) {w : ℝ} (hw : 0 < w) (s : ℕ)
    {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT j t^5) ≤
      C*((j:ℝ)+1)^d*laggedHistoryRho^j) :
    volume.real (⋃ i ∈ laggedEarlyMeshSelected n w s, laggedEarlyMeshBin (laggedEarlyPrefix n w) i) ≤
      (2049*(C*laggedHistoryRho^2*laggedEarlyThresholdFactor^5 +
        (laggedFirstGapRight-laggedFirstGapLeft)))*((n:ℝ)+2)^d*Real.exp (-((s:ℝ)/1000000)*w) :=
  (measureReal_biUnion_finset_le _ _).trans (laggedEarlyMeshSelected_sum n hw s hC hfifth)

end Favard
