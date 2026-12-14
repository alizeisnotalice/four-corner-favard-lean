import Favard.RefinedIntervalJoin
import Favard.CoarseTangent331615.Certificate

namespace Favard

theorem verifiedThirdGapBeforeLeft
    : refinedSpatialInverseInput (331615/331937) (10363/10373) := by
  have moment6 : refinedSpatialInverseInput (331615/331937) (10363/10373) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 221184) (lower := 331615) (upper := 331616) (rate := 118975/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent331615.inverseMoment
  exact moment6

end Favard
