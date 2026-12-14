import Favard.RefinedIntervalJoin
import Favard.CoarseTangent276372.Certificate
import Favard.CoarseTangent165825.Certificate

namespace Favard

theorem verifiedThirdGapAfter20To22
    : refinedSpatialInverseInput (2559/2561) (82913/82975) := by
  have moment20 : refinedSpatialInverseInput (2559/2561) (18425/18439) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 184320) (lower := 276372) (upper := 276375) (rate := 118901/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent276372.inverseMoment
  have moment22 : refinedSpatialInverseInput (18425/18439) (82913/82975) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 110592) (lower := 165825) (upper := 165826) (rate := 118795/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent165825.inverseMoment
  exact (moment20.append moment22)

end Favard
