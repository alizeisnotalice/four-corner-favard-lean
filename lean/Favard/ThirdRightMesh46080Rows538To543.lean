import Favard.AdjacentDualPrefix
import Favard.DualRowsShard538
import Favard.DualRowsShard539
import Favard.DualRowsShard540
import Favard.DualRowsShard541
import Favard.DualRowsShard542
import Favard.DualRowsShard543

/-! Consecutive same-mesh archived cells in the third-right interval. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_ThirdRightMesh46080Rows538To543 :
    spatialInverseSquareBound (4313/8640) (34507/69120) := by
  let r : Fin 6 → Template := ![row538Sharded, row539Sharded, row540Sharded, row541Sharded, row542Sharded, row543Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row538Sharded_checked
    · exact row539Sharded_checked
    · exact row540Sharded_checked
    · exact row541Sharded_checked
    · exact row542Sharded_checked
    · exact row543Sharded_checked
  have hs : ∀ i, (r i).R = 46080 ∧ (r i).A = 69008 + i.val ∧
      (r i).B = 69008 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 46080 69008 5 (by decide) r hc hs
  change spatialInverseSquareBound ((69008:ℝ)/(3*46080))
    ((69008+5+1)/(3*46080)) at h
  rw [show (69008:ℝ)/(3*46080) = 4313/8640 by norm_num,
      show (69008+5+1:ℝ)/(3*46080) = 34507/69120 by norm_num] at h
  exact @h

end Favard
