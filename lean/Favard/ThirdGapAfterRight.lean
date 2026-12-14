import Favard.RefinedIntervalJoin
import Favard.CoarseTangent276439.Certificate

namespace Favard

theorem verifiedThirdGapAfterRight
    : refinedSpatialInverseInput (196579/196637) (6911/6913) := by
  have moment48 : refinedSpatialInverseInput (196579/196637) (6911/6913) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 184320) (lower := 276439) (upper := 276440) (rate := 118911/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent276439.inverseMoment
  exact moment48

end Favard
