import Favard.CertifiedAdjacentRates
import Favard.DualRows327Packed
import Favard.DualRows328Packed
import Favard.DualRows329Packed
import Favard.DualRows330Packed
import Favard.DualRows331Packed
import Favard.DualRows332Packed
import Favard.DualRows333Packed
import Favard.DualRows334Packed
import Favard.DualRows335Packed
import Favard.DualRows336Packed

/-! The full block of thirteen consecutive rows on the 5760 mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_rows324_336 : spatialInverseSquareBound (7386/17280) (7399/17280) := by
  let r : Fin 13 → Template := ![
    row324Packed,row325Packed,row326Packed,row327Packed,row328Packed,row329Packed,row330Packed,
    row331Packed,row332Packed,row333Packed,row334Packed,row335Packed,row336Packed]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row324Packed_checked
    · exact row325Packed_checked
    · exact row326Packed_checked
    · exact row327Packed_checked
    · exact row328Packed_checked
    · exact row329Packed_checked
    · exact row330Packed_checked
    · exact row331Packed_checked
    · exact row332Packed_checked
    · exact row333Packed_checked
    · exact row334Packed_checked
    · exact row335Packed_checked
    · exact row336Packed_checked
  have hs : ∀ i, (r i).R = 5760 ∧ (r i).A = 7386+i.val ∧ (r i).B = 7386+i.val+1 := by
    intro i
    fin_cases i <;> exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 5760 7386 12 (by decide) r hc hs
  change spatialInverseSquareBound ((7386 : ℝ)/(3*5760)) ((7386+12+1)/(3*5760)) at h
  rw [show (7386 : ℝ)/(3*5760)=7386/17280 by norm_num,
      show (7386+12+1 : ℝ)/(3*5760)=7399/17280 by norm_num] at h
  exact @h

theorem certified_rate_mesh5760 : exteriorRateBound (1231/1649) (7399/9881) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_rows324_336

theorem certified_slopeOrderThrough_7399_9881 : slopeOrderThrough (7399/9881) :=
  slopeOrderThrough_append (a:=1231/1649) (by norm_num) (by norm_num) (by norm_num)
    certified_slopeOrderThrough_1231_1649 certified_rate_mesh5760

theorem rate_certifiedPrefixThrough_7399_9881 {c : ℝ} (hc : 1/2 < c) : exteriorRateBound c (7399/9881) := by
  apply exteriorRateBound_append (rate_certifiedPrefix hc)
  apply patchRateBound_mono _ certified_rate_mesh5760
  intro t ht
  exact ⟨lt_of_le_of_lt (by norm_num : (1231/1649 : ℝ) ≤ 821/1099) ht.1,ht.2⟩

end Favard
