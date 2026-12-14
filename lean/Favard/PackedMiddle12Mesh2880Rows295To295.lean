import Favard.AdjacentDualPrefix
import Favard.DualRowsShard295

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh2880Rows295To295 :
    spatialInverseSquareBound (523/1080) (31/64) := by
  let r : Fin 1 → Template := ![row295Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row295Sharded_checked
  have hs : ∀ i, (r i).R = 2880 ∧ (r i).A = 4184 + i.val ∧
      (r i).B = 4184 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 2880 4184 0 (by decide) r hc hs
  change spatialInverseSquareBound ((4184:ℝ)/(3*2880))
    ((4184+0+1)/(3*2880)) at h
  rw [show (4184:ℝ)/(3*2880) = 523/1080 by norm_num,
      show (4184+0+1:ℝ)/(3*2880) = 31/64 by norm_num] at h
  exact @h

end Favard
