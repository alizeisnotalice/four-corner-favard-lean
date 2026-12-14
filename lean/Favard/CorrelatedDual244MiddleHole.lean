import Favard.CorrelatedDual244Exterior
import Favard.DualRows247Packed
import Favard.DualRows248Packed
import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates

/-! The seventh component of the middle band's ordinary dual rows. -/
noncomputable section
open Set

namespace Favard.DualCorrelated

private theorem remaining_cell_pair :
    spatialInverseSquareBound (1937/4320) (1939/4320) := by
  let r : Fin 2 → DualRows.Template := ![DualRows.row247Packed,DualRows.row248Packed]
  have hr (i : Fin 2) : DualRows.Checked (r i) := by
    fin_cases i
    · exact DualRows.row247Packed_checked
    · exact DualRows.row248Packed_checked
  have hs (i : Fin 2) : (r i).R=1440 ∧ (r i).A=1937+i.val ∧ (r i).B=1937+i.val+1 := by
    fin_cases i <;> decide +kernel
  have h : spatialInverseSquareBound (1937/(3*1440)) ((1937+1+1)/(3*1440)) :=
    spatialInverseSquareBound_of_consecutive_rows
      (R := 1440) (s := 1937) (k := 1) (by decide) r hr hs
  rw [show (3*1440:ℝ)=4320 by norm_num, show (1937+1+1:ℝ)=1939 by norm_num] at h
  exact @h

theorem rate_middleHole6_tail : exteriorRateBound (1937/2383) (1939/2381) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) remaining_cell_pair

/-- The component is `[967/720,1939/1440]` in the original shift coordinate
and is entry 6, counting from zero, in `ordinaryDualHoles .middle`. -/
theorem rate_middleHole6 : exteriorRateBound (967/1193) (1939/2381) := by
  apply exteriorRateBound_append (b := (1937/2383:ℝ)) _ rate_middleHole6_tail
  apply patchRateBound_mono _ row244_exteriorRateBound
  intro t ht
  exact ⟨(by norm_num : (1933/(4320-1933):ℝ) ≤ 967/1193).trans_lt ht.1,
    by simpa only [show (4320:ℝ)-1937=2383 by norm_num] using ht.2⟩

#print axioms rate_middleHole6_tail
#print axioms rate_middleHole6

end Favard.DualCorrelated
