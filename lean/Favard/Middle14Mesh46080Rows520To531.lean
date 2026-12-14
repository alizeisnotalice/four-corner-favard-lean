import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard520
import Favard.DualRowsShard521
import Favard.DualRowsShard522
import Favard.DualRowsShard523
import Favard.DualRowsShard524
import Favard.DualRowsShard525
import Favard.DualRowsShard526
import Favard.DualRowsShard527
import Favard.DualRowsShard528
import Favard.DualRowsShard529
import Favard.DualRowsShard530
import Favard.DualRowsShard531

/-! Consecutive original inverse-square certificates on a fixed mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle14Mesh46080Rows520To531 :
    spatialInverseSquareBound (11429/23040) (11431/23040) := by
  let r : Fin 12 → Template := ![row520Sharded, row521Sharded, row522Sharded, row523Sharded, row524Sharded, row525Sharded, row526Sharded, row527Sharded, row528Sharded, row529Sharded, row530Sharded, row531Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row520Sharded_checked
    · exact row521Sharded_checked
    · exact row522Sharded_checked
    · exact row523Sharded_checked
    · exact row524Sharded_checked
    · exact row525Sharded_checked
    · exact row526Sharded_checked
    · exact row527Sharded_checked
    · exact row528Sharded_checked
    · exact row529Sharded_checked
    · exact row530Sharded_checked
    · exact row531Sharded_checked
  have hs : ∀ i, (r i).R = 46080 ∧ (r i).A = 68574 + i.val ∧
      (r i).B = 68574 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 46080 68574 11
    (by decide) r hc hs
  change spatialInverseSquareBound ((68574:ℝ)/(3*46080))
    ((68574+11+1)/(3*46080)) at h
  rw [show (68574:ℝ)/(3*46080) = 11429/23040 by norm_num,
      show (68574+11+1:ℝ)/(3*46080) = 11431/23040 by norm_num] at h
  exact @h

theorem rate_Middle14Mesh46080Rows520To531 : exteriorRateBound (11429/11611)
    (11431/11609) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle14Mesh46080Rows520To531

end Favard
