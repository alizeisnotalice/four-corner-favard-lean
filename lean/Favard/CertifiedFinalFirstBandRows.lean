import Favard.FinalFirstBandArithmetic
import Favard.DualRowsShard567
import Favard.DualRowsShard568
import Favard.DualRowsShard569
import Favard.DualRowsShard570

/-! The final four ordinary square-moment certificates in the first exterior interval. -/

noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_rows567_570 :
    spatialInverseSquareBound (118468/276480) (118472/276480) :=
  spatialInverseSquareBound_of_four_final_rows
    row567Sharded row568Sharded row569Sharded row570Sharded
    row567Sharded_checked row568Sharded_checked row569Sharded_checked row570Sharded_checked
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

theorem rate_rows567_570 : exteriorRateBound (29617/39503) (14809/19751) :=
  exteriorRateBound_of_final_spatialInverseSquareBound spatialInverseSquareBound_rows567_570

end Favard
