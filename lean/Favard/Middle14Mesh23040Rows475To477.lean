import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard475
import Favard.DualRowsShard476
import Favard.DualRowsShard477

/-! Consecutive original inverse-square certificates on a fixed mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle14Mesh23040Rows475To477 :
    spatialInverseSquareBound (2857/5760) (11429/23040) := by
  let r : Fin 3 → Template := ![row475Sharded, row476Sharded, row477Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row475Sharded_checked
    · exact row476Sharded_checked
    · exact row477Sharded_checked
  have hs : ∀ i, (r i).R = 23040 ∧ (r i).A = 34284 + i.val ∧
      (r i).B = 34284 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 23040 34284 2
    (by decide) r hc hs
  change spatialInverseSquareBound ((34284:ℝ)/(3*23040))
    ((34284+2+1)/(3*23040)) at h
  rw [show (34284:ℝ)/(3*23040) = 2857/5760 by norm_num,
      show (34284+2+1:ℝ)/(3*23040) = 11429/23040 by norm_num] at h
  exact @h

theorem rate_Middle14Mesh23040Rows475To477 : exteriorRateBound (2857/2903)
    (11429/11611) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle14Mesh23040Rows475To477

end Favard
