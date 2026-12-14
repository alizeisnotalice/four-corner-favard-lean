import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard463
import Favard.DualRowsShard464
import Favard.DualRowsShard465
import Favard.DualRowsShard466
import Favard.DualRowsShard467
import Favard.DualRowsShard468
import Favard.DualRowsShard469
import Favard.DualRowsShard470
import Favard.DualRowsShard471
import Favard.DualRowsShard472
import Favard.DualRowsShard473
import Favard.DualRowsShard474

/-! Exact consecutive original p=2 archive rows 463–474 for the shortened first middle residual. -/
noncomputable section
namespace Favard
open DualRows

private def firstRows463To474_rows : Fin 12 → Template := ![row463Sharded,row464Sharded,row465Sharded,row466Sharded,row467Sharded,row468Sharded,row469Sharded,row470Sharded,row471Sharded,row472Sharded,row473Sharded,row474Sharded]
private theorem firstRows463To474_checked (i : Fin 12) : Checked (firstRows463To474_rows i) := by
  fin_cases i
  · exact row463Sharded_checked
  · exact row464Sharded_checked
  · exact row465Sharded_checked
  · exact row466Sharded_checked
  · exact row467Sharded_checked
  · exact row468Sharded_checked
  · exact row469Sharded_checked
  · exact row470Sharded_checked
  · exact row471Sharded_checked
  · exact row472Sharded_checked
  · exact row473Sharded_checked
  · exact row474Sharded_checked
private theorem firstRows463To474_match (i : Fin 12) :
    (firstRows463To474_rows i).R = 23040 ∧ (firstRows463To474_rows i).A = 29630 + i.val ∧
      (firstRows463To474_rows i).B = 29630 + i.val + 1 := by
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

theorem spatialInverseSquareBound_firstRows463To474 :
    spatialInverseSquareBound (2963/6912) (14821/34560) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 23040 29630 11
    (by decide) firstRows463To474_rows firstRows463To474_checked firstRows463To474_match
  change spatialInverseSquareBound ((29630 : ℝ)/(3*23040))
    ((29630+11+1)/(3*23040)) at h
  rw [show (3*23040 : ℝ) = 69120 by norm_num] at h
  rw [show ((29630+11+1 : ℝ)/69120) = (14821/34560) by norm_num] at h
  rw [show (29630 : ℝ)/69120 = (2963/6912:ℝ) by norm_num] at h
  unfold spatialInverseSquareBound at h ⊢
  intro ε hε hε'
  exact h hε hε'

theorem rate_middle_first_463To474 :
    exteriorRateBound (2963/3949) (14821/19739) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    spatialInverseSquareBound_firstRows463To474
#print axioms rate_middle_first_463To474
end Favard
