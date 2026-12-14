import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard517
import Favard.DualRowsShard518
import Favard.DualRowsShard519

/-! Exact consecutive original p=2 archive rows 517–519 for the shortened first middle residual. -/
noncomputable section
namespace Favard
open DualRows

private def firstRows517To519_rows : Fin 3 → Template := ![row517Sharded,row518Sharded,row519Sharded]
private theorem firstRows517To519_checked (i : Fin 3) : Checked (firstRows517To519_rows i) := by
  fin_cases i
  · exact row517Sharded_checked
  · exact row518Sharded_checked
  · exact row519Sharded_checked
private theorem firstRows517To519_match (i : Fin 3) :
    (firstRows517To519_rows i).R = 46080 ∧ (firstRows517To519_rows i).A = 59257 + i.val ∧
      (firstRows517To519_rows i).B = 59257 + i.val + 1 := by
  fin_cases i
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

theorem spatialInverseSquareBound_firstRows517To519 :
    spatialInverseSquareBound (59257/138240) (2963/6912) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 46080 59257 2
    (by decide) firstRows517To519_rows firstRows517To519_checked firstRows517To519_match
  change spatialInverseSquareBound ((59257 : ℝ)/(3*46080))
    ((59257+2+1)/(3*46080)) at h
  rw [show (3*46080 : ℝ) = 138240 by norm_num] at h
  rw [show ((59257+2+1 : ℝ)/138240) = (2963/6912) by norm_num] at h
  unfold spatialInverseSquareBound at h ⊢
  intro ε hε hε'
  exact h hε hε'

theorem rate_middle_first_517To519 :
    exteriorRateBound (59257/78983) (2963/3949) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    spatialInverseSquareBound_firstRows517To519
#print axioms rate_middle_first_517To519
end Favard
