import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard415
import Favard.DualRowsShard416
import Favard.DualRowsShard417
import Favard.DualRowsShard418
import Favard.DualRowsShard419

/-! Exact consecutive original p=2 archive rows 415–419 for the shortened first middle residual. -/
noncomputable section
namespace Favard
open DualRows

private def firstRows415To419_rows : Fin 5 → Template := ![row415Sharded,row416Sharded,row417Sharded,row418Sharded,row419Sharded]
private theorem firstRows415To419_checked (i : Fin 5) : Checked (firstRows415To419_rows i) := by
  fin_cases i
  · exact row415Sharded_checked
  · exact row416Sharded_checked
  · exact row417Sharded_checked
  · exact row418Sharded_checked
  · exact row419Sharded_checked
private theorem firstRows415To419_match (i : Fin 5) :
    (firstRows415To419_rows i).R = 11520 ∧ (firstRows415To419_rows i).A = 14821 + i.val ∧
      (firstRows415To419_rows i).B = 14821 + i.val + 1 := by
  fin_cases i
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

theorem spatialInverseSquareBound_firstRows415To419 :
    spatialInverseSquareBound (14821/34560) (2471/5760) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 11520 14821 4
    (by decide) firstRows415To419_rows firstRows415To419_checked firstRows415To419_match
  change spatialInverseSquareBound ((14821 : ℝ)/(3*11520))
    ((14821+4+1)/(3*11520)) at h
  rw [show (3*11520 : ℝ) = 34560 by norm_num] at h
  rw [show ((14821+4+1 : ℝ)/34560) = (2471/5760) by norm_num] at h
  unfold spatialInverseSquareBound at h ⊢
  intro ε hε hε'
  exact h hε hε'

theorem rate_middle_first_415To419 :
    exteriorRateBound (14821/19739) (2471/3289) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    spatialInverseSquareBound_firstRows415To419
#print axioms rate_middle_first_415To419
end Favard
