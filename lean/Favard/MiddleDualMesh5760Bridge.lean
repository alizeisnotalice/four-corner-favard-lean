import Favard.AdjacentDualPrefix
import Favard.DualRows349Packed
import Favard.DualRows350Packed
import Favard.DualRows351Packed

noncomputable section
namespace Favard
open DualRows

/-- Three consecutive radius-5760 rows ending where the radius-2880 bridge begins. -/
theorem spatialInverseSquareBound_middle_dual_mesh5760 :
    spatialInverseSquareBound (7425/17280) (7428/17280) := by
  let r : Fin 3 → Template := ![row349Packed, row350Packed, row351Packed]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row349Packed_checked
    · exact row350Packed_checked
    · exact row351Packed_checked
  have hs : ∀ i, (r i).R = 5760 ∧ (r i).A = 7425+i.val ∧ (r i).B = 7425+i.val+1 := by
    intro i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 5760 7425 2 (by decide) r hc hs
  change spatialInverseSquareBound ((7425 : ℝ)/(3*5760)) ((7425+2+1)/(3*5760)) at h
  rw [show (7425 : ℝ)/(3*5760) = 7425/17280 by norm_num,
    show (7425+2+1 : ℝ)/(3*5760) = 7428/17280 by norm_num] at h
  exact @h

theorem rate_middle_dual_mesh5760 : exteriorRateBound (55/73) (619/821) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_middle_dual_mesh5760

end Favard
