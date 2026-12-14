import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard318
import Favard.DualRowsShard319
import Favard.DualRowsShard320
import Favard.DualRowsShard321
import Favard.DualRowsShard322
import Favard.DualRowsShard323

/-! Consecutive original inverse-square certificates on a fixed mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle14Mesh2880Rows318To323 :
    spatialInverseSquareBound (1069/2160) (2141/4320) := by
  let r : Fin 6 → Template := ![row318Sharded, row319Sharded, row320Sharded, row321Sharded, row322Sharded, row323Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row318Sharded_checked
    · exact row319Sharded_checked
    · exact row320Sharded_checked
    · exact row321Sharded_checked
    · exact row322Sharded_checked
    · exact row323Sharded_checked
  have hs : ∀ i, (r i).R = 2880 ∧ (r i).A = 4276 + i.val ∧
      (r i).B = 4276 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 2880 4276 5
    (by decide) r hc hs
  change spatialInverseSquareBound ((4276:ℝ)/(3*2880))
    ((4276+5+1)/(3*2880)) at h
  rw [show (4276:ℝ)/(3*2880) = 1069/2160 by norm_num,
      show (4276+5+1:ℝ)/(3*2880) = 2141/4320 by norm_num] at h
  exact @h

theorem rate_Middle14Mesh2880Rows318To323 : exteriorRateBound (1069/1091)
    (2141/2179) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle14Mesh2880Rows318To323

end Favard
