import Favard.RefinedIntervalJoin
import Favard.CoarseTangent331616.Certificate
import Favard.CoarseTangent221078.Certificate
import Favard.CoarseTangent221079.Certificate
import Favard.CoarseTangent221080.Certificate
import Favard.CoarseTangent184234.Certificate
import Favard.CoarseTangent147388.Certificate

namespace Favard

theorem verifiedThirdGapBeforeInterior
    : refinedSpatialInverseInput (10363/10373) (15353/15367) := by
  have moment7 : refinedSpatialInverseInput (10363/10373) (110539/110645) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 221184) (lower := 331616) (upper := 331617) (rate := 119083/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent331616.inverseMoment
  have moment8 : refinedSpatialInverseInput (110539/110645) (73693/73763) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 147456) (lower := 221078) (upper := 221079) (rate := 119089/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent221078.inverseMoment
  have moment9 : refinedSpatialInverseInput (73693/73763) (27635/27661) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 147456) (lower := 221079) (upper := 221080) (rate := 118934/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent221079.inverseMoment
  have moment10 : refinedSpatialInverseInput (27635/27661) (221081/221287) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 147456) (lower := 221080) (upper := 221081) (rate := 118827/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent221080.inverseMoment
  have moment11 : refinedSpatialInverseInput (221081/221287) (36847/36881) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 122880) (lower := 184234) (upper := 184235) (rate := 118918/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent184234.inverseMoment
  have moment12 : refinedSpatialInverseInput (36847/36881) (15353/15367) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 98304) (lower := 147388) (upper := 147389) (rate := 119046/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent147388.inverseMoment
  exact (((((moment7.append moment8).append moment9).append moment10).append moment11).append moment12)

end Favard
