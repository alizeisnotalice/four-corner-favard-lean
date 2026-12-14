import Favard.AdjacentDualPrefix
import Favard.DualRowsShard266
import Favard.DualRowsShard267
import Favard.DualRowsShard268
import Favard.DualRowsShard269
import Favard.DualRowsShard270

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh1440Rows266To270 :
    spatialInverseSquareBound (2111/4320) (529/1080) := by
  let r : Fin 5 → Template := ![row266Sharded, row267Sharded, row268Sharded, row269Sharded, row270Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row266Sharded_checked
    · exact row267Sharded_checked
    · exact row268Sharded_checked
    · exact row269Sharded_checked
    · exact row270Sharded_checked
  have hs : ∀ i, (r i).R = 1440 ∧ (r i).A = 2111 + i.val ∧
      (r i).B = 2111 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 2111 4 (by decide) r hc hs
  change spatialInverseSquareBound ((2111:ℝ)/(3*1440))
    ((2111+4+1)/(3*1440)) at h
  rw [show (2111:ℝ)/(3*1440) = 2111/4320 by norm_num,
      show (2111+4+1:ℝ)/(3*1440) = 529/1080 by norm_num] at h
  exact @h

end Favard
