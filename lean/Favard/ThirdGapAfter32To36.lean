import Favard.RefinedIntervalJoin
import Favard.CoarseTangent73707.Certificate
import Favard.CoarseTangent147416.Certificate
import Favard.CoarseTangent110563.Certificate
import Favard.CoarseTangent196558.Certificate
import Favard.CoarseTangent122850.Certificate

namespace Favard

theorem verifiedThirdGapAfter32To36
    : refinedSpatialInverseInput (61423/61457) (122851/122909) := by
  have moment32 : refinedSpatialInverseInput (61423/61457) (18427/18437) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 49152) (lower := 73707) (upper := 73708) (rate := 118910/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent73707.inverseMoment
  have moment33 : refinedSpatialInverseInput (18427/18437) (73709/73747) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 98304) (lower := 147416) (upper := 147418) (rate := 118992/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent147416.inverseMoment
  have moment34 : refinedSpatialInverseInput (73709/73747) (27641/27655) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 73728) (lower := 110563) (upper := 110564) (rate := 118708/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent110563.inverseMoment
  have moment35 : refinedSpatialInverseInput (27641/27655) (4095/4097) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 131072) (lower := 196558) (upper := 196560) (rate := 119077/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent196558.inverseMoment
  have moment36 : refinedSpatialInverseInput (4095/4097) (122851/122909) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 81920) (lower := 122850) (upper := 122851) (rate := 118998/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent122850.inverseMoment
  exact ((((moment32.append moment33).append moment34).append moment35).append moment36)

end Favard
