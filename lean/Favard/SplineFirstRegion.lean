import Favard.SplineRows.Batch00
import Favard.SplineRows.Batch01
import Favard.SplineRows.Batch02
import Favard.SplineRows.Batch03
import Favard.SplineRows.Batch05
import Favard.SplineRows.Batch06
import Favard.SplineRows.Batch13
import Favard.SplineRows.Batch14
import Favard.SplineRows.Batch25
import Favard.SplineReplay
import Favard.Cover

/-! Continuous witnesses on the first band of the original covering table. -/
namespace Favard

/-- Indices in the covering table are one-based archive row numbers. -/
private def firstRangeRows : List (ℕ × SplineRow) := [
  (1, rangeRow000), (2, rangeRow001), (3, rangeRow002), (4, rangeRow003),
  (5, rangeRow004), (6, rangeRow005), (7, rangeRow006), (8, rangeRow007),
  (9, rangeRow008), (10, rangeRow009), (11, rangeRow010), (12, rangeRow011),
  (13, rangeRow012), (22, rangeRow021), (23, rangeRow022), (24, rangeRow023),
  (25, rangeRow024), (26, rangeRow025), (27, rangeRow026), (28, rangeRow027),
  (29, rangeRow028), (30, rangeRow029), (62, rangeRow061), (63, rangeRow062),
  (64, rangeRow063), (65, rangeRow064), (66, rangeRow065), (67, rangeRow066),
  (68, rangeRow067), (69, rangeRow068), (70, rangeRow069), (122, rangeRow121),
  (123, rangeRow122), (124, rangeRow123), (125, rangeRow124), (126, rangeRow125)]

private theorem firstRangeRows_checked : ∀ p ∈ firstRangeRows, p.2.Checked := by
  unfold firstRangeRows
  refine List.forall_mem_cons.mpr ⟨rangeRow000_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow001_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow002_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow003_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow004_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow005_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow006_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow007_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow008_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow009_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow010_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow011_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow012_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow021_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow022_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow023_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow024_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow025_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow026_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow027_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow028_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow029_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow061_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow062_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow063_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow064_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow065_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow066_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow067_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow068_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow069_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow121_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow122_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow123_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow124_checked, ?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow125_checked, ?_⟩
  simp

private def matchesFirstRange (line : Cover.Row) : Bool :=
  match line with
  | .continuous i n a b =>
    firstRangeRows.any fun (j, row) => decide (j = i ∧ row.n = n ∧ row.a = a ∧ row.b = b)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem firstRange_matches : Cover.Band.first.rows.all matchesFirstRange = true := by
  decide +kernel

/-- Every continuous row of the first band gives relative growth on its whole interval. -/
theorem cover_first_continuous_growth {i n a b : ℕ}
    (hr : Cover.Row.continuous i n a b ∈ Cover.Band.first.rows)
    (t : ℝ) (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (ht : (Cover.Row.continuous i n a b).On (normShift t)) (m l : ℕ) :
    (1/50:ℝ)*(7/8:ℝ)^l * energyIncrement m t ≤ energyIncrement (m+l) t := by
  have hm := List.all_eq_true.mp firstRange_matches _ hr
  simp only [matchesFirstRange] at hm
  obtain ⟨⟨j, row⟩, hrow, hd⟩ := List.any_eq_true.mp hm
  obtain ⟨_, hn, ha, hb⟩ := of_decide_eq_true hd
  have hc := firstRangeRows_checked (j, row) hrow
  have hn' : 0 < (n:ℝ) := by
    rw [← hn]
    exact_mod_cast hc.positiveSize
  have hpos : 0 < (12:ℝ)*n := by positivity
  obtain ⟨h₁,h₂⟩ := ht
  simp only [Cover.Row.ends, Cover.Pt.val, Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂
  apply SplineRow.checked_growth hc hl hu _ m l
  rw [hn,ha,hb]
  exact ⟨by simpa [mul_comm] using (div_le_iff₀ hpos).mp h₁,
    by simpa [mul_comm] using (le_div_iff₀ hpos).mp h₂⟩

end Favard
