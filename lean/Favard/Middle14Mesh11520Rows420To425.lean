import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard420
import Favard.DualRowsShard421
import Favard.DualRowsShard422
import Favard.DualRowsShard423
import Favard.DualRowsShard424
import Favard.DualRowsShard425

/-! Consecutive original inverse-square certificates on a fixed mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle14Mesh11520Rows420To425 :
    spatialInverseSquareBound (119/240) (2857/5760) := by
  let r : Fin 6 → Template := ![row420Sharded, row421Sharded, row422Sharded, row423Sharded, row424Sharded, row425Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row420Sharded_checked
    · exact row421Sharded_checked
    · exact row422Sharded_checked
    · exact row423Sharded_checked
    · exact row424Sharded_checked
    · exact row425Sharded_checked
  have hs : ∀ i, (r i).R = 11520 ∧ (r i).A = 17136 + i.val ∧
      (r i).B = 17136 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 11520 17136 5
    (by decide) r hc hs
  change spatialInverseSquareBound ((17136:ℝ)/(3*11520))
    ((17136+5+1)/(3*11520)) at h
  rw [show (17136:ℝ)/(3*11520) = 119/240 by norm_num,
      show (17136+5+1:ℝ)/(3*11520) = 2857/5760 by norm_num] at h
  exact @h

theorem rate_Middle14Mesh11520Rows420To425 : exteriorRateBound (119/121)
    (2857/2903) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle14Mesh11520Rows420To425

end Favard
