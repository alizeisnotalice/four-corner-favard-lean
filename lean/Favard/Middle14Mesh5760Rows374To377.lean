import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard374
import Favard.DualRowsShard375
import Favard.DualRowsShard376
import Favard.DualRowsShard377

/-! Consecutive original inverse-square certificates on a fixed mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle14Mesh5760Rows374To377 :
    spatialInverseSquareBound (2141/4320) (119/240) := by
  let r : Fin 4 → Template := ![row374Sharded, row375Sharded, row376Sharded, row377Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row374Sharded_checked
    · exact row375Sharded_checked
    · exact row376Sharded_checked
    · exact row377Sharded_checked
  have hs : ∀ i, (r i).R = 5760 ∧ (r i).A = 8564 + i.val ∧
      (r i).B = 8564 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 5760 8564 3
    (by decide) r hc hs
  change spatialInverseSquareBound ((8564:ℝ)/(3*5760))
    ((8564+3+1)/(3*5760)) at h
  rw [show (8564:ℝ)/(3*5760) = 2141/4320 by norm_num,
      show (8564+3+1:ℝ)/(3*5760) = 119/240 by norm_num] at h
  exact @h

theorem rate_Middle14Mesh5760Rows374To377 : exteriorRateBound (2141/2179)
    (119/121) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle14Mesh5760Rows374To377

end Favard
