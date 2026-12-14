import Favard.RefinedIntervalJoin
import Favard.CoarseTangent165826.Certificate
import Favard.CoarseTangent165827.Certificate
import Favard.CoarseTangent221104.Certificate
import Favard.CoarseTangent110553.Certificate

namespace Favard

theorem verifiedThirdGapAfter23To26
    : refinedSpatialInverseInput (82913/82975) (55277/55315) := by
  have moment23 : refinedSpatialInverseInput (82913/82975) (165827/165949) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 110592) (lower := 165826) (upper := 165827) (rate := 119099/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent165826.inverseMoment
  have moment24 : refinedSpatialInverseInput (165827/165949) (13819/13829) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 110592) (lower := 165827) (upper := 165828) (rate := 119069/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent165827.inverseMoment
  have moment25 : refinedSpatialInverseInput (13819/13829) (36851/36877) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 147456) (lower := 221104) (upper := 221106) (rate := 118862/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent221104.inverseMoment
  have moment26 : refinedSpatialInverseInput (36851/36877) (55277/55315) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 73728) (lower := 110553) (upper := 110554) (rate := 118638/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent110553.inverseMoment
  exact (((moment23.append moment24).append moment25).append moment26)

end Favard
