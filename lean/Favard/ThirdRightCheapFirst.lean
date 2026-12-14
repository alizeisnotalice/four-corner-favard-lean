import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard2041

/-! The first checked regridded cell for the third ordinary interval. -/
noncomputable section
namespace Favard

open DualRows

theorem third_right_first_checked_regrid : exteriorRateBound (34507/34613) (4601/4615) := by
  apply exteriorRateBound_of_spatialInverseSquareBound (lo := 34507/69120) (hi := 4601/9216)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  have h := normalizedCover (ι := Unit) (fun _ => row2041Sharded)
    (fun _ => row2041Sharded_checked) (34507/23040) (4601/3072) (by
      intro u hu
      refine ⟨(), ?_, ?_⟩
      · change (138028:ℝ) ≤ (92160:ℝ)*u
        linarith only [hu.1]
      · change (92160:ℝ)*u ≤ (138030:ℝ)
        linarith only [hu.2]) he he'
  simpa only [show (34507/23040:ℝ)/3 = 34507/69120 by norm_num,
    show (4601/3072:ℝ)/3 = 4601/9216 by norm_num] using h

end Favard
