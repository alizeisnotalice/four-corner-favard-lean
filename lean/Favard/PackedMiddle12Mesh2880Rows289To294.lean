import Favard.AdjacentDualPrefix
import Favard.DualRowsShard289
import Favard.DualRowsShard290
import Favard.DualRowsShard291
import Favard.DualRowsShard292
import Favard.DualRowsShard293
import Favard.DualRowsShard294

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh2880Rows289To294 :
    spatialInverseSquareBound (1043/2160) (2089/4320) := by
  let r : Fin 6 → Template := ![row289Sharded, row290Sharded, row291Sharded, row292Sharded, row293Sharded, row294Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row289Sharded_checked
    · exact row290Sharded_checked
    · exact row291Sharded_checked
    · exact row292Sharded_checked
    · exact row293Sharded_checked
    · exact row294Sharded_checked
  have hs : ∀ i, (r i).R = 2880 ∧ (r i).A = 4172 + i.val ∧
      (r i).B = 4172 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 2880 4172 5 (by decide) r hc hs
  change spatialInverseSquareBound ((4172:ℝ)/(3*2880))
    ((4172+5+1)/(3*2880)) at h
  rw [show (4172:ℝ)/(3*2880) = 1043/2160 by norm_num,
      show (4172+5+1:ℝ)/(3*2880) = 2089/4320 by norm_num] at h
  exact @h

end Favard
