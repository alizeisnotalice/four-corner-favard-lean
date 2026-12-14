import Favard.AdjacentDualPrefix
import Favard.DualRows259
import Favard.DualRows260

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh1440Rows259To260 :
    spatialInverseSquareBound (521/1080) (1043/2160) := by
  let r : Fin 2 → Template := ![row259, row260]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row259_checked
    · exact row260_checked
  have hs : ∀ i, (r i).R = 1440 ∧ (r i).A = 2084 + i.val ∧
      (r i).B = 2084 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 2084 1 (by decide) r hc hs
  change spatialInverseSquareBound ((2084:ℝ)/(3*1440))
    ((2084+1+1)/(3*1440)) at h
  rw [show (2084:ℝ)/(3*1440) = 521/1080 by norm_num,
      show (2084+1+1:ℝ)/(3*1440) = 1043/2160 by norm_num] at h
  exact @h

end Favard
