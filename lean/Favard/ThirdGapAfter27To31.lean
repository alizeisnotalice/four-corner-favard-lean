import Favard.RefinedIntervalJoin
import Favard.CoarseTangent98270.Certificate
import Favard.CoarseTangent73703.Certificate
import Favard.CoarseTangent61420.Certificate
import Favard.CoarseTangent61421.Certificate
import Favard.CoarseTangent61422.Certificate

namespace Favard

theorem verifiedThirdGapAfter27To31
    : refinedSpatialInverseInput (55277/55315) (61423/61457) := by
  have moment27 : refinedSpatialInverseInput (55277/55315) (32757/32779) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 65536) (lower := 98270) (upper := 98271) (rate := 118748/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent98270.inverseMoment
  have moment28 : refinedSpatialInverseInput (32757/32779) (3071/3073) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 49152) (lower := 73703) (upper := 73704) (rate := 118878/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent73703.inverseMoment
  have moment29 : refinedSpatialInverseInput (3071/3073) (61421/61459) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 40960) (lower := 61420) (upper := 61421) (rate := 118396/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent61420.inverseMoment
  have moment30 : refinedSpatialInverseInput (61421/61459) (10237/10243) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 40960) (lower := 61421) (upper := 61422) (rate := 118640/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent61421.inverseMoment
  have moment31 : refinedSpatialInverseInput (10237/10243) (61423/61457) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 40960) (lower := 61422) (upper := 61423) (rate := 119001/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent61422.inverseMoment
  exact ((((moment27.append moment28).append moment29).append moment30).append moment31)

end Favard
