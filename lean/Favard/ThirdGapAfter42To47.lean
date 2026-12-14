import Favard.RefinedIntervalJoin
import Favard.CoarseTangent82928.Certificate
import Favard.CoarseTangent82929.Certificate
import Favard.CoarseTangent98287.Certificate
import Favard.CoarseTangent122860.Certificate
import Favard.CoarseTangent165862.Certificate
import Favard.CoarseTangent196578.Certificate

namespace Favard

theorem verifiedThirdGapAfter42To47
    : refinedSpatialInverseInput (5183/5185) (196579/196637) := by
  have moment42 : refinedSpatialInverseInput (5183/5185) (27643/27653) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 55296) (lower := 82928) (upper := 82929) (rate := 118707/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent82928.inverseMoment
  have moment43 : refinedSpatialInverseInput (27643/27653) (41465/41479) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 55296) (lower := 82929) (upper := 82930) (rate := 118994/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent82929.inverseMoment
  have moment44 : refinedSpatialInverseInput (41465/41479) (6143/6145) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 65536) (lower := 98287) (upper := 98288) (rate := 118732/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent98287.inverseMoment
  have moment45 : refinedSpatialInverseInput (6143/6145) (122861/122899) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 81920) (lower := 122860) (upper := 122861) (rate := 119092/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent122860.inverseMoment
  have moment46 : refinedSpatialInverseInput (122861/122899) (165863/165913) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 110592) (lower := 165862) (upper := 165863) (rate := 119041/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent165862.inverseMoment
  have moment47 : refinedSpatialInverseInput (165863/165913) (196579/196637) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 131072) (lower := 196578) (upper := 196579) (rate := 119065/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent196578.inverseMoment
  exact (((((moment42.append moment43).append moment44).append moment45).append moment46).append moment47)

end Favard
