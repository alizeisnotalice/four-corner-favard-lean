import Favard.CertifiedAdjacentRates
import Favard.PackedMiddle12Mesh1440Rows259To260
import Favard.PackedMiddle12Mesh2880Rows289To294
import Favard.PackedMiddle12Mesh5760Rows352To363
import Favard.PackedMiddle12Mesh2880Rows295To295
import Favard.PackedMiddle12Mesh5760Rows364To373
import Favard.PackedMiddle12Mesh2880Rows296To303
import Favard.PackedMiddle12Mesh1440Rows261To265
import Favard.PackedMiddle12Mesh2880Rows304To317
import Favard.PackedMiddle12Mesh1440Rows266To270

namespace Favard

noncomputable section

private theorem rate0 : exteriorRateBound (521/559) (1043/1117) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh1440Rows259To260

private theorem rate1 : exteriorRateBound (1043/1117) (2089/2231) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh2880Rows289To294

private theorem rate2 : exteriorRateBound (2089/2231) (523/557) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh5760Rows352To363

private theorem rate3 : exteriorRateBound (523/557) (31/33) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh2880Rows295To295

private theorem rate4 : exteriorRateBound (31/33) (419/445) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh5760Rows364To373

private theorem rate5 : exteriorRateBound (419/445) (2099/2221) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh2880Rows296To303

private theorem rate6 : exteriorRateBound (2099/2221) (263/277) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh1440Rows261To265

private theorem rate7 : exteriorRateBound (263/277) (2111/2209) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh2880Rows304To317

private theorem rate8 : exteriorRateBound (2111/2209) (529/551) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) spatialInverseSquareBound_Middle12Mesh1440Rows266To270

theorem rate_middle_dual_hole12 : exteriorRateBound (521/559) (529/551) :=
  (exteriorRateBound_append (exteriorRateBound_append (exteriorRateBound_append (exteriorRateBound_append (exteriorRateBound_append (exteriorRateBound_append (exteriorRateBound_append (exteriorRateBound_append rate0 rate1) rate2) rate3) rate4) rate5) rate6) rate7) rate8)

#print axioms rate_middle_dual_hole12
end
end Favard
