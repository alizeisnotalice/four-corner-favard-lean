import Favard.AdjacentDualPrefix
import Favard.DualRowsFirstBandNextGap
import Favard.DualRows324Packed
import Favard.DualRows325Packed
import Favard.DualRows326Packed

/-! Unconditional initial part of the next compact exterior intervals. -/
noncomputable section
namespace Favard

theorem certified_slopeOrderThrough_1231_1649 : slopeOrderThrough (1231/1649) :=
  slopeOrderThrough_1231_1649 DualRows.inverseSquareFirstBandNextGap

open DualRows in
theorem spatialInverseSquareBound_rows324_326 : spatialInverseSquareBound (7386/17280) (7389/17280) := by
  let r : Fin 3 → Template := ![row324Packed,row325Packed,row326Packed]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row324Packed_checked
    · exact row325Packed_checked
    · exact row326Packed_checked
  have hs : ∀ i, (r i).R = 5760 ∧ (r i).A = 7386+i.val ∧ (r i).B = 7386+i.val+1 := by
    intro i
    fin_cases i <;> exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 5760 7386 2 (by decide) r hc hs
  change spatialInverseSquareBound ((7386 : ℝ)/(3*5760)) ((7386+2+1)/(3*5760)) at h
  rw [show (7386 : ℝ)/(3*5760)=7386/17280 by norm_num,
      show (7386+2+1 : ℝ)/(3*5760)=7389/17280 by norm_num] at h
  exact @h

theorem certified_slopeOrderThrough_821_1099 : slopeOrderThrough (821/1099) :=
  slopeOrderThrough_append (a:=1231/1649) (by norm_num) (by norm_num) (by norm_num)
    certified_slopeOrderThrough_1231_1649
    (exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) spatialInverseSquareBound_rows324_326)

end Favard
