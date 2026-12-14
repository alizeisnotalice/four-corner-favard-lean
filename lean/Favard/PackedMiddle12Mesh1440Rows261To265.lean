import Favard.AdjacentDualPrefix
import Favard.DualRows261
import Favard.DualRowsShard262
import Favard.DualRowsShard263
import Favard.DualRowsShard264
import Favard.DualRowsShard265

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh1440Rows261To265 :
    spatialInverseSquareBound (2099/4320) (263/540) := by
  let r : Fin 5 → Template := ![row261, row262Sharded, row263Sharded, row264Sharded, row265Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row261_checked
    · exact row262Sharded_checked
    · exact row263Sharded_checked
    · exact row264Sharded_checked
    · exact row265Sharded_checked
  have hs : ∀ i, (r i).R = 1440 ∧ (r i).A = 2099 + i.val ∧
      (r i).B = 2099 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 2099 4 (by decide) r hc hs
  change spatialInverseSquareBound ((2099:ℝ)/(3*1440))
    ((2099+4+1)/(3*1440)) at h
  rw [show (2099:ℝ)/(3*1440) = 2099/4320 by norm_num,
      show (2099+4+1:ℝ)/(3*1440) = 263/540 by norm_num] at h
  exact @h

end Favard
