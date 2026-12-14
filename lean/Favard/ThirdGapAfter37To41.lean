import Favard.RefinedIntervalJoin
import Favard.CoarseTangent122851.Certificate
import Favard.CoarseTangent122852.Certificate
import Favard.CoarseTangent122853.Certificate
import Favard.CoarseTangent98283.Certificate
import Favard.CoarseTangent82927.Certificate

namespace Favard

theorem verifiedThirdGapAfter37To41
    : refinedSpatialInverseInput (122851/122909) (5183/5185) := by
  have moment37 : refinedSpatialInverseInput (122851/122909) (30713/30727) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 81920) (lower := 122851) (upper := 122852) (rate := 119098/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent122851.inverseMoment
  have moment38 : refinedSpatialInverseInput (30713/30727) (40951/40969) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 81920) (lower := 122852) (upper := 122853) (rate := 119083/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent122852.inverseMoment
  have moment39 : refinedSpatialInverseInput (40951/40969) (61427/61453) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 81920) (lower := 122853) (upper := 122854) (rate := 118760/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent122853.inverseMoment
  have moment40 : refinedSpatialInverseInput (61427/61453) (24571/24581) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 65536) (lower := 98283) (upper := 98284) (rate := 119042/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent98283.inverseMoment
  have moment41 : refinedSpatialInverseInput (24571/24581) (5183/5185) := by
    apply refinedSpatialInverseInput.of_row
      (grid := 55296) (lower := 82927) (upper := 82928) (rate := 119028/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [refinedRho])
    exact @CoarseTangent82927.inverseMoment
  exact ((((moment37.append moment38).append moment39).append moment40).append moment41)

end Favard
