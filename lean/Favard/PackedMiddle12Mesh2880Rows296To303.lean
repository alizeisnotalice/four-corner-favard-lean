import Favard.AdjacentDualPrefix
import Favard.DualRowsShard296
import Favard.DualRowsShard297
import Favard.DualRowsShard298
import Favard.DualRowsShard299
import Favard.DualRowsShard300
import Favard.DualRowsShard301
import Favard.DualRowsShard302
import Favard.DualRowsShard303

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh2880Rows296To303 :
    spatialInverseSquareBound (419/864) (2099/4320) := by
  let r : Fin 8 → Template := ![row296Sharded, row297Sharded, row298Sharded, row299Sharded, row300Sharded, row301Sharded, row302Sharded, row303Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row296Sharded_checked
    · exact row297Sharded_checked
    · exact row298Sharded_checked
    · exact row299Sharded_checked
    · exact row300Sharded_checked
    · exact row301Sharded_checked
    · exact row302Sharded_checked
    · exact row303Sharded_checked
  have hs : ∀ i, (r i).R = 2880 ∧ (r i).A = 4190 + i.val ∧
      (r i).B = 4190 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 2880 4190 7 (by decide) r hc hs
  change spatialInverseSquareBound ((4190:ℝ)/(3*2880))
    ((4190+7+1)/(3*2880)) at h
  rw [show (4190:ℝ)/(3*2880) = 419/864 by norm_num,
      show (4190+7+1:ℝ)/(3*2880) = 2099/4320 by norm_num] at h
  exact @h

end Favard
