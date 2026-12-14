import Favard.RowIntervals
import Favard.SplineRangeGrowth

/-! Exact dual components of the middle and third original bands, with a compact
rate reduction using the checked growth theorem on every continuous row. -/
noncomputable section
open Set MeasureTheory
namespace Favard

/-- The dual-row components in the original shift coordinate. -/
def ordinaryDualHoles : Cover.Band → List (Cover.Pt × Cover.Pt)
  | .middle => [
    (⟨118511,92160⟩, ⟨233,180⟩),
    (⟨311,240⟩, ⟨187,144⟩),
    (⟨1871,1440⟩, ⟨469,360⟩),
    (⟨959,720⟩, ⟨961,720⟩),
    (⟨641,480⟩, ⟨481,360⟩),
    (⟨1931,1440⟩, ⟨1933,1440⟩),
    (⟨967,720⟩, ⟨1939,1440⟩),
    (⟨1943,1440⟩, ⟨389,288⟩),
    (⟨1963,1440⟩, ⟨131,96⟩),
    (⟨403,288⟩, ⟨2017,1440⟩),
    (⟨127,90⟩, ⟨113,80⟩),
    (⟨2039,1440⟩, ⟨2041,1440⟩),
    (⟨521,360⟩, ⟨529,360⟩),
    (⟨59,40⟩, ⟨237,160⟩),
    (⟨1069,720⟩, ⟨45989,30720⟩)]
  | .third => [(⟨6899,4608⟩, ⟨27631,18432⟩)]
  | _ => []

/-- Inverse of the original shift coordinate on the basic band. -/
def Cover.Pt.slope (q : Cover.Pt) : ℝ := q.val/(3-q.val)

private def dualIn (g : Cover.Pt × Cover.Pt) (r : Cover.Row) : Bool :=
  match r with
  | .dual .. => g.1.before r.ends.1 && r.ends.2.before g.2
  | _ => false

private def coveredByDualHole (b : Cover.Band) (r : Cover.Row) : Bool :=
  match r with
  | .continuous .. => true
  | .dual .. => (ordinaryDualHoles b).any fun g => dualIn g r
  | _ => false

private def holeSize (g : Cover.Pt × Cover.Pt) : Bool :=
  let lo : Cover.Pt := ⟨1,1⟩
  let hi : Cover.Pt := ⟨3,2⟩
  lo.before g.1 && g.1.before g.2 && g.2.before hi

set_option maxRecDepth 8192 in
private theorem dual_holes_enclose {b : Cover.Band} (hb : b = .middle ∨ b = .third) :
    b.rows.all (coveredByDualHole b) = true := by
  rcases hb with rfl | rfl <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem dual_holes_chain {b : Cover.Band} (hb : b = .middle ∨ b = .third) :
    (ordinaryDualHoles b).all (fun g => Cover.chain g.1 g.2 (b.rows.filter (dualIn g))) = true := by
  rcases hb with rfl | rfl <;> decide +kernel

private theorem dual_holes_size {b : Cover.Band} (hb : b = .middle ∨ b = .third) :
    (ordinaryDualHoles b).all holeSize = true := by
  rcases hb with rfl | rfl <;> decide +kernel

private theorem dual_row_has_hole {b : Cover.Band} (hb : b = .middle ∨ b = .third)
    {i p R a d : ℕ} (hr : Cover.Row.dual i p R a d ∈ b.rows) :
    ∃ g ∈ ordinaryDualHoles b, g.1.before (Cover.Row.dual i p R a d).ends.1 = true ∧
      (Cover.Row.dual i p R a d).ends.2.before g.2 = true := by
  have h := List.all_eq_true.mp (dual_holes_enclose hb) _ hr
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp h
  exact ⟨g,hg,by simpa only [dualIn,Bool.and_eq_true] using ht⟩

/-- The closed union of the original dual rows is exactly the listed components. -/
theorem ordinary_dual_holes_exact {b : Cover.Band} (hb : b = .middle ∨ b = .third) {u : ℝ} :
    (∃ i p R a d : ℕ, Cover.Row.dual i p R a d ∈ b.rows ∧
      (Cover.Row.dual i p R a d).On u) ↔
      ∃ g ∈ ordinaryDualHoles b, u ∈ Icc g.1.val g.2.val := by
  constructor
  · rintro ⟨i,p,R,a,d,hr,h⟩
    obtain ⟨g,hg,hlo,hhi⟩ := dual_row_has_hole hb hr
    exact ⟨g,hg,⟨(Cover.Pt.before_sound hlo).trans h.1,
      h.2.trans (Cover.Pt.before_sound hhi)⟩⟩
  · rintro ⟨g,hg,hu⟩
    have hchain := List.all_eq_true.mp (dual_holes_chain hb) g hg
    obtain ⟨r,hr,hu⟩ := Cover.chain_sound hchain hu.1 hu.2
    obtain ⟨hr,hkind⟩ := List.mem_filter.mp hr
    cases r with
    | dual i p R a d => exact ⟨i,p,R,a,d,hr,hu⟩
    | continuous | refined | flat => simp [dualIn] at hkind

private def strictlyBefore (q r : Cover.Pt) : Bool :=
  decide (0 < q.den ∧ 0 < r.den ∧ q.num*r.den < r.num*q.den)

private theorem strictlyBefore_sound {q r : Cover.Pt} (h : strictlyBefore q r = true) :
    q.val < r.val := by
  obtain ⟨hq,hr,h⟩ := of_decide_eq_true h
  exact (div_lt_div_iff₀ (by exact_mod_cast hq : 0 < (q.den:ℝ))
    (by exact_mod_cast hr : 0 < (r.den:ℝ))).2 (by exact_mod_cast h)

theorem ordinary_dual_holes_separated {b : Cover.Band} (hb : b = .middle ∨ b = .third) :
    (ordinaryDualHoles b).Pairwise (fun g g' => g.2.val < g'.1.val) := by
  have separated : (ordinaryDualHoles b).Pairwise (fun g g' => strictlyBefore g.2 g'.1 = true) := by
    rcases hb with rfl | rfl <;> decide +kernel
  exact separated.imp fun h => strictlyBefore_sound h

private def isDual : Cover.Row → Bool
  | .dual .. => true
  | _ => false

set_option maxRecDepth 8192 in
theorem ordinary_dual_counts :
    (ordinaryDualHoles .middle).length = 15 ∧ Cover.middleRows.countP isDual = 262 ∧
      (ordinaryDualHoles .third).length = 1 ∧ Cover.thirdRows.countP isDual = 74 ∧
      Cover.thirdRows.all isDual = true := by decide +kernel

private theorem inShiftInterval_iff {a d t : ℝ} (had : a ≤ d) (hd : d ≤ 3/2)
    (ht : 1/2 ≤ t) :
    t ∈ Icc (a/(3-a)) (d/(3-d)) ↔ normShift t ∈ Icc a d := by
  simp only [mem_Icc,normShift]
  rw [div_le_iff₀ (by linarith : 0 < 3-a), le_div_iff₀ (by linarith : 0 < 3-d),
    le_div_iff₀ (by linarith : 0 < 1+t), div_le_iff₀ (by linarith : 0 < 1+t)]
  constructor <;> rintro ⟨hl,hu⟩ <;> exact ⟨by linarith only [hl],by linarith only [hu]⟩

private theorem pointed_interval_valid {b : Cover.Band} (hb : b = .middle ∨ b = .third)
    {g : Cover.Pt × Cover.Pt} (hg : g ∈ ordinaryDualHoles b) :
    1 ≤ g.1.val ∧ g.1.val ≤ g.2.val ∧ g.2.val ≤ 3/2 := by
  have h := List.all_eq_true.mp (dual_holes_size hb) g hg
  simp only [holeSize,Bool.and_eq_true] at h
  obtain ⟨⟨hl,hm⟩,hu⟩ := h
  have hl' : (⟨1,1⟩ : Cover.Pt).val ≤ g.1.val := Cover.Pt.before_sound hl
  have hu' : g.2.val ≤ (⟨3,2⟩ : Cover.Pt).val := Cover.Pt.before_sound hu
  exact ⟨by simpa [Cover.Pt.val] using hl', Cover.Pt.before_sound hm,
    by simpa [Cover.Pt.val] using hu'⟩

private theorem ordinary_assigned_valid {b : Cover.Band} (hb : b = .middle ∨ b = .third) :
    1 ≤ b.assigned.1.val ∧ 1/2 < b.assigned.1.slope ∧
    b.assigned.1.val ≤ b.assigned.2.val ∧ b.assigned.2.val ≤ 3/2 := by
  rcases hb with rfl | rfl <;> norm_num [Cover.Band.assigned,Cover.Band.bounds,Cover.Pt.slope,Cover.Pt.val]

private theorem patchRateBound_Icc_of_rate {a d : ℝ} (h : exteriorRateBound a d) :
    patchRateBound (Icc a d) := by
  have ho : patchRateBound (Ioc a d) := h
  unfold patchRateBound at *
  simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=a) (b:=d))]
    using ho

/-- Only the original dual components require further rate estimates. Continuous
rows use the checked spline archive, and any known dual components can be supplied
individually. -/
theorem rate_of_Band_continuous_and_partial_dual {b : Cover.Band}
    (hb : b = .middle ∨ b = .third)
    (hdual : ∀ g ∈ ordinaryDualHoles b, exteriorRateBound g.1.slope g.2.slope) :
    exteriorRateBound b.assigned.1.slope b.assigned.2.slope := by
  let c := b.assigned.1.slope
  let d := b.assigned.2.slope
  obtain ⟨ha,hc,had,hd⟩ := ordinary_assigned_valid hb
  have hD : d ≤ 1 := (Cover.inverse_u (ha.trans had) hd).2.1
  let R := fun i : Fin b.rows.length => rowSlopeSet c b (b.rows.get i)
  apply patchRateBound_of_finite_cover measurableSet_Ioc R (fun _ => measurableSet_rowSlopeSet ..)
  · intro t ht
    have ht' : t ∈ Ioc c d := ht
    have hJ := (inShiftInterval_iff had hd (hc.le.trans ht'.1.le)).mp ⟨ht'.1.le,ht'.2⟩
    obtain ⟨r,hr,hrow⟩ := Cover.assigned_subset b hJ.1 hJ.2
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    refine ⟨i,⟨⟨ht'.1,ht'.2.trans hD⟩,hJ,?_⟩⟩
    change (b.rows.get i).On _
    rwa [hi]
  · intro i
    let r := b.rows.get i
    have hr : r ∈ b.rows := List.get_mem ..
    have hkind := List.all_eq_true.mp (dual_holes_enclose hb) r hr
    change patchRateBound (rowSlopeSet c b r)
    generalize hrow : r = row at *
    cases row with
    | continuous i n a v =>
      apply patchRateBound_of_row_intervals hc
      intro α β hα hαβ hβ hrow
      exact exterior_rate_of_growth hα hαβ hβ (by norm_num : (0:ℝ) < 1/50)
        (fun m l t ht => cover_continuous_growth b hr (hα.le.trans ht.1) (ht.2.trans hβ) (hrow t ht) m l)
    | dual i p R a v =>
      obtain ⟨g,hg,hlo,hhi⟩ := dual_row_has_hole hb hr
      obtain ⟨_,hh,hu⟩ := pointed_interval_valid hb hg
      apply patchRateBound_mono _ (patchRateBound_Icc_of_rate (hdual g hg))
      intro t ht
      have ht' : t ∈ Ioc c 1 := ht.1
      have hOn : (Cover.Row.dual i p R a v).On (normShift t) := ht.2.2
      exact (inShiftInterval_iff hh hu (hc.le.trans ht'.1.le)).mpr
        ⟨(Cover.Pt.before_sound hlo).trans hOn.1, hOn.2.trans (Cover.Pt.before_sound hhi)⟩
    | refined | flat => simp [coveredByDualHole] at hkind

theorem rate_middle_of_dual_holes
    (h : ∀ g ∈ ordinaryDualHoles .middle, exteriorRateBound g.1.slope g.2.slope) :
    exteriorRateBound (118511/157969) (45989/46171) := by
  convert
    rate_of_Band_continuous_and_partial_dual (Or.inl rfl) h
      using 1 <;> norm_num [Cover.Band.assigned,Cover.Band.bounds,Cover.Pt.slope,Cover.Pt.val]

end Favard
