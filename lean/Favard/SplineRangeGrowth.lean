import Favard.SplineRows.Batch00
import Favard.SplineRows.Batch01
import Favard.SplineRows.Batch02
import Favard.SplineRows.Batch03
import Favard.SplineRows.Batch04
import Favard.SplineRows.Batch05
import Favard.SplineRows.Batch06
import Favard.SplineRows.Batch07
import Favard.SplineRows.Batch08
import Favard.SplineRows.Batch09
import Favard.SplineRows.Batch10
import Favard.SplineRows.Batch11
import Favard.SplineRows.Batch12
import Favard.SplineRows.Batch13
import Favard.SplineRows.Batch14
import Favard.SplineRows.Batch15
import Favard.SplineRows.Batch16
import Favard.SplineRows.Batch17
import Favard.SplineRows.Batch18
import Favard.SplineRows.Batch19
import Favard.SplineRows.Batch20
import Favard.SplineRows.Batch21
import Favard.SplineRows.Batch22
import Favard.SplineRows.Batch23
import Favard.SplineRows.Batch24
import Favard.SplineRows.Batch25
import Favard.SplineRows.Batch26
import Favard.SplineRows.Batch27
import Favard.SplineReplay
import Favard.Cover

/-! Checked interval templates from the published archive. -/
namespace Favard

/-- Archive order; the first archive row has identifier one in the covering table. -/
def rangeTemplateRows : List SplineRow := [
  rangeRow000, rangeRow001, rangeRow002, rangeRow003, rangeRow004, rangeRow005,
  rangeRow006, rangeRow007, rangeRow008, rangeRow009, rangeRow010, rangeRow011,
  rangeRow012, rangeRow013, rangeRow014, rangeRow015, rangeRow016, rangeRow017,
  rangeRow018, rangeRow019, rangeRow020, rangeRow021, rangeRow022, rangeRow023,
  rangeRow024, rangeRow025, rangeRow026, rangeRow027, rangeRow028, rangeRow029,
  rangeRow030, rangeRow031, rangeRow032, rangeRow033, rangeRow034, rangeRow035,
  rangeRow036, rangeRow037, rangeRow038, rangeRow039, rangeRow040, rangeRow041,
  rangeRow042, rangeRow043, rangeRow044, rangeRow045, rangeRow046, rangeRow047,
  rangeRow048, rangeRow049, rangeRow050, rangeRow051, rangeRow052, rangeRow053,
  rangeRow054, rangeRow055, rangeRow056, rangeRow057, rangeRow058, rangeRow059,
  rangeRow060, rangeRow061, rangeRow062, rangeRow063, rangeRow064, rangeRow065,
  rangeRow066, rangeRow067, rangeRow068, rangeRow069, rangeRow070, rangeRow071,
  rangeRow072, rangeRow073, rangeRow074, rangeRow075, rangeRow076, rangeRow077,
  rangeRow078, rangeRow079, rangeRow080, rangeRow081, rangeRow082, rangeRow083,
  rangeRow084, rangeRow085, rangeRow086, rangeRow087, rangeRow088, rangeRow089,
  rangeRow090, rangeRow091, rangeRow092, rangeRow093, rangeRow094, rangeRow095,
  rangeRow096, rangeRow097, rangeRow098, rangeRow099, rangeRow100, rangeRow101,
  rangeRow102, rangeRow103, rangeRow104, rangeRow105, rangeRow106, rangeRow107,
  rangeRow108, rangeRow109, rangeRow110, rangeRow111, rangeRow112, rangeRow113,
  rangeRow114, rangeRow115, rangeRow116, rangeRow117, rangeRow118, rangeRow119,
  rangeRow120, rangeRow121, rangeRow122, rangeRow123, rangeRow124, rangeRow125,
  rangeRow126, rangeRow127, rangeRow128, rangeRow129, rangeRow130, rangeRow131,
  rangeRow132, rangeRow133, rangeRow134, rangeRow135]

set_option maxRecDepth 8192 in
theorem rangeTemplateRows_length : rangeTemplateRows.length = 136 := rfl

/-- Number of actual positions examined by the twelve residue-class tests. -/
def SplineRow.checkedVertexCount (r : SplineRow) : ℕ :=
  ((List.range (r.b+1-r.a)).map fun j =>
    ((List.range 12).map fun z =>
      if r.active (r.a+j) z then (48*r.n-z)/12+1 else 0).sum).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem rangeTemplate_vertexCount :
    (rangeTemplateRows.map SplineRow.checkedVertexCount).sum = 2000076 := by decide +kernel

set_option maxRecDepth 8192 in
theorem rangeTemplate_knotCount : (rangeTemplateRows.map fun r => r.n+1).sum = 63376 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem rangeTemplateRows_checked : ∀ r ∈ rangeTemplateRows, r.Checked := by
  unfold rangeTemplateRows
  refine List.forall_mem_cons.mpr ⟨rangeRow000_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow001_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow002_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow003_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow004_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow005_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow006_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow007_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow008_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow009_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow010_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow011_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow012_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow013_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow014_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow015_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow016_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow017_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow018_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow019_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow020_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow021_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow022_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow023_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow024_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow025_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow026_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow027_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow028_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow029_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow030_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow031_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow032_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow033_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow034_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow035_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow036_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow037_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow038_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow039_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow040_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow041_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow042_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow043_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow044_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow045_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow046_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow047_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow048_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow049_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow050_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow051_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow052_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow053_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow054_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow055_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow056_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow057_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow058_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow059_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow060_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow061_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow062_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow063_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow064_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow065_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow066_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow067_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow068_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow069_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow070_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow071_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow072_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow073_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow074_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow075_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow076_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow077_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow078_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow079_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow080_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow081_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow082_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow083_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow084_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow085_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow086_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow087_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow088_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow089_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow090_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow091_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow092_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow093_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow094_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow095_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow096_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow097_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow098_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow099_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow100_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow101_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow102_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow103_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow104_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow105_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow106_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow107_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow108_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow109_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow110_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow111_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow112_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow113_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow114_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow115_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow116_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow117_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow118_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow119_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow120_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow121_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow122_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow123_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow124_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow125_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow126_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow127_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow128_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow129_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow130_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow131_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow132_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow133_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow134_checked,?_⟩
  refine List.forall_mem_cons.mpr ⟨rangeRow135_checked,?_⟩
  simp

/-- The relative growth estimate on every one of the 136 integer-certified intervals. -/
theorem rangeTemplate_growth {r : SplineRow} (hr : r ∈ rangeTemplateRows) {t : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) (ht : 12*r.n*normShift t ∈ Set.Icc (r.a:ℝ) (r.b:ℝ)) (m l : ℕ) :
    (1/50:ℝ)*(7/8:ℝ)^l*energyIncrement m t ≤ energyIncrement (m+l) t :=
  SplineRow.checked_growth (rangeTemplateRows_checked _ hr) hl hu ht m l

private def matchesRangeTemplate : Cover.Row → Bool
  | .continuous i n a b =>
    match rangeTemplateRows[i-1]? with
    | some row => decide (row.n=n ∧ row.a=a ∧ row.b=b)
    | none => false
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cover_matchesRangeTemplate (b : Cover.Band) :
    b.rows.all matchesRangeTemplate = true := by cases b <;> decide +kernel

/-- Any continuous row in the existing covering table uses exactly its checked template. -/
theorem cover_continuous_growth (band : Cover.Band) {i n a b : ℕ}
    (hr : Cover.Row.continuous i n a b ∈ band.rows) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (ht : (Cover.Row.continuous i n a b).On (normShift t)) (m l : ℕ) :
    (1/50:ℝ)*(7/8:ℝ)^l*energyIncrement m t ≤ energyIncrement (m+l) t := by
  have hm := List.all_eq_true.mp (cover_matchesRangeTemplate band) _ hr
  simp only [matchesRangeTemplate] at hm
  cases he : rangeTemplateRows[i-1]? with
  | none => simp [he] at hm
  | some row =>
    rw [he] at hm
    have hd : row.n=n ∧ row.a=a ∧ row.b=b := of_decide_eq_true hm
    have hr' : row ∈ rangeTemplateRows := List.mem_of_getElem? he
    have hpos : 0 < (12:ℝ)*n := by
      rw [← hd.1]; positivity [(rangeTemplateRows_checked row hr').positiveSize]
    obtain ⟨h₁,h₂⟩ := ht
    simp only [Cover.Row.ends, Cover.Pt.val, Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂
    apply rangeTemplate_growth hr' hl hu _ m l
    rw [hd.1,hd.2.1,hd.2.2]
    exact ⟨by linarith only [(div_le_iff₀ hpos).mp h₁,mul_comm (normShift t) (12*n)],
      by linarith only [(le_div_iff₀ hpos).mp h₂,mul_comm (normShift t) (12*n)]⟩

end Favard
