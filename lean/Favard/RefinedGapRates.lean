import Favard.RefinedChosenExterior

/-! The original second and third rate intervals using the actual smoothed kernel. -/
namespace Favard

theorem refined_gap_two_rate_of_spatial
    (hsp : refinedSpatialInverseInput (45989/46171) (6899/6925)) :
    exteriorRateBound (45989/46171) (6899/6925) :=
  refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num) hsp

theorem refined_gap_three_rate_of_spatial
    (hsp : refinedSpatialInverseInput (27631/27665) (138221/138259)) :
    exteriorRateBound (27631/27665) (138221/138259) :=
  refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num) hsp

end Favard
