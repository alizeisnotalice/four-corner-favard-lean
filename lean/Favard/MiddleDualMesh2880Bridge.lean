import Favard.AdjacentDualPrefix
import Favard.DualRows283Packed
import Favard.DualRows284Packed
import Favard.DualRows285Packed
import Favard.DualRows286Packed

noncomputable section
namespace Favard
open DualRows

/-- Four consecutive archive rows immediately preceding the certified middle suffix. -/
theorem spatialInverseSquareBound_middle_dual_mesh2880 :
    spatialInverseSquareBound (3714/8640) (3718/8640) := by
  let r : Fin 4 → Template := ![row283Packed, row284Packed, row285Packed, row286Packed]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row283Packed_checked
    · exact row284Packed_checked
    · exact row285Packed_checked
    · exact row286Packed_checked
  have hs : ∀ i, (r i).R = 2880 ∧ (r i).A = 3714+i.val ∧ (r i).B = 3714+i.val+1 := by
    intro i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 2880 3714 3 (by decide) r hc hs
  change spatialInverseSquareBound ((3714 : ℝ)/(3*2880)) ((3714+3+1)/(3*2880)) at h
  rw [show (3714 : ℝ)/(3*2880) = 3714/8640 by norm_num,
    show (3714+3+1 : ℝ)/(3*2880) = 3718/8640 by norm_num] at h
  exact @h

theorem rate_middle_dual_mesh2880 : exteriorRateBound (619/821) (1859/2461) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_middle_dual_mesh2880

end Favard
