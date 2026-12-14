import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard571
import Favard.DualRowsShard572
import Favard.DualRowsShard573

/-! Exact consecutive original p=2 archive rows 571–573 for the shortened first middle residual. -/
noncomputable section
namespace Favard
open DualRows

private def firstRows571To573_rows : Fin 3 → Template := ![row571Sharded,row572Sharded,row573Sharded]
private theorem firstRows571To573_checked (i : Fin 3) : Checked (firstRows571To573_rows i) := by
  fin_cases i
  · exact row571Sharded_checked
  · exact row572Sharded_checked
  · exact row573Sharded_checked
private theorem firstRows571To573_match (i : Fin 3) :
    (firstRows571To573_rows i).R = 92160 ∧ (firstRows571To573_rows i).A = 118511 + i.val ∧
      (firstRows571To573_rows i).B = 118511 + i.val + 1 := by
  fin_cases i
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

theorem spatialInverseSquareBound_firstRows571To573 :
    spatialInverseSquareBound (118511/276480) (59257/138240) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 92160 118511 2
    (by decide) firstRows571To573_rows firstRows571To573_checked firstRows571To573_match
  change spatialInverseSquareBound ((118511 : ℝ)/(3*92160))
    ((118511+2+1)/(3*92160)) at h
  rw [show (3*92160 : ℝ) = 276480 by norm_num] at h
  rw [show ((118511+2+1 : ℝ)/276480) = (59257/138240) by norm_num] at h
  unfold spatialInverseSquareBound at h ⊢
  intro ε hε hε'
  exact h hε hε'

theorem rate_middle_first_571To573 :
    exteriorRateBound (118511/157969) (59257/78983) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    spatialInverseSquareBound_firstRows571To573
#print axioms rate_middle_first_571To573
end Favard

namespace Favard
theorem rate_middle_first_remainder_after_571_573
    (hTail : exteriorRateBound (59257/78983) (55/73)) :
    exteriorRateBound (118511/157969) (55/73) :=
  exteriorRateBound_append rate_middle_first_571To573 hTail
#print axioms rate_middle_first_remainder_after_571_573
end Favard
