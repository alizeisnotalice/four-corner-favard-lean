import Favard.ThirdRightMesh46080Rows538To543

/-! The checked first six cells of the remaining third ordinary interval. -/
namespace Favard

theorem third_right_verified_prefix : exteriorRateBound (4313/4327) (34507/34613) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_ThirdRightMesh46080Rows538To543

end Favard
