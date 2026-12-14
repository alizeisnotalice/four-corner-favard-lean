import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard574
import Favard.DualRowsShard575
import Favard.DualRowsShard576
import Favard.DualRowsShard577
import Favard.DualRowsShard578

/-! Consecutive original inverse-square certificates on a fixed mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle14Mesh92160Rows574To578 :
    spatialInverseSquareBound (68981/138240) (45989/92160) := by
  let r : Fin 5 → Template := ![row574Sharded, row575Sharded, row576Sharded, row577Sharded, row578Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row574Sharded_checked
    · exact row575Sharded_checked
    · exact row576Sharded_checked
    · exact row577Sharded_checked
    · exact row578Sharded_checked
  have hs : ∀ i, (r i).R = 92160 ∧ (r i).A = 137962 + i.val ∧
      (r i).B = 137962 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 92160 137962 4
    (by decide) r hc hs
  change spatialInverseSquareBound ((137962:ℝ)/(3*92160))
    ((137962+4+1)/(3*92160)) at h
  rw [show (137962:ℝ)/(3*92160) = 68981/138240 by norm_num,
      show (137962+4+1:ℝ)/(3*92160) = 45989/92160 by norm_num] at h
  exact @h

theorem rate_Middle14Mesh92160Rows574To578 : exteriorRateBound (68981/69259)
    (45989/46171) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle14Mesh92160Rows574To578

end Favard
