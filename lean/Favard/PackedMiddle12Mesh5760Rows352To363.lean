import Favard.AdjacentDualPrefix
import Favard.DualRowsShard352
import Favard.DualRowsShard353
import Favard.DualRowsShard354
import Favard.DualRowsShard355
import Favard.DualRowsShard356
import Favard.DualRowsShard357
import Favard.DualRowsShard358
import Favard.DualRowsShard359
import Favard.DualRowsShard360
import Favard.DualRowsShard361
import Favard.DualRowsShard362
import Favard.DualRowsShard363

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh5760Rows352To363 :
    spatialInverseSquareBound (2089/4320) (523/1080) := by
  let r : Fin 12 → Template := ![row352Sharded, row353Sharded, row354Sharded, row355Sharded, row356Sharded, row357Sharded, row358Sharded, row359Sharded, row360Sharded, row361Sharded, row362Sharded, row363Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row352Sharded_checked
    · exact row353Sharded_checked
    · exact row354Sharded_checked
    · exact row355Sharded_checked
    · exact row356Sharded_checked
    · exact row357Sharded_checked
    · exact row358Sharded_checked
    · exact row359Sharded_checked
    · exact row360Sharded_checked
    · exact row361Sharded_checked
    · exact row362Sharded_checked
    · exact row363Sharded_checked
  have hs : ∀ i, (r i).R = 5760 ∧ (r i).A = 8356 + i.val ∧
      (r i).B = 8356 + i.val + 1 := by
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
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 5760 8356 11 (by decide) r hc hs
  change spatialInverseSquareBound ((8356:ℝ)/(3*5760))
    ((8356+11+1)/(3*5760)) at h
  rw [show (8356:ℝ)/(3*5760) = 2089/4320 by norm_num,
      show (8356+11+1:ℝ)/(3*5760) = 523/1080 by norm_num] at h
  exact @h

end Favard
