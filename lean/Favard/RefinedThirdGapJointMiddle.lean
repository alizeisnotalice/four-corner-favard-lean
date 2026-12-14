import Favard.J3InverseToRefinedRate
import Favard.CoarseTangent82907.Certificate
import Favard.CoarseTangent165816.Certificate
import Favard.CoarseTangent221092.Certificate
import Favard.CoarseTangent122831.Certificate
import Favard.CertifiedAdjacentRates

/-! Join checked middle intervals of the third refined gap. -/
noncomputable section
namespace Favard

private theorem checked_left_middle_rate :
    exteriorRateBound (82907/82981) (2303/2305) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 55296) (lower := 82907)
    (upper := 82908) (rate := 118571/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact @CoarseTangent82907.inverseMoment ε he he'

private theorem first_joint_middle_rate :
    exteriorRateBound (2303/2305) (55273/55319) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 110592) (lower := 165816)
    (upper := 165819) (rate := 118723/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact @CoarseTangent165816.inverseMoment ε he he'

private theorem next_joint_middle_rate :
    exteriorRateBound (55273/55319) (27637/27659) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 147456) (lower := 221092)
    (upper := 221096) (rate := 119060/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact @CoarseTangent221092.inverseMoment ε he he'

private theorem checked_next_middle_rate :
    exteriorRateBound (27637/27659) (2559/2561) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 81920)
    (lower := 122831+1/9) (upper := 122832) (rate := 118796/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact J3InverseJoin.restrict (by norm_num) le_rfl
    (@CoarseTangent122831.inverseMoment ε he he')

theorem refined_gap_three_joint_middle_rate :
    exteriorRateBound (82907/82981) (2559/2561) :=
  exteriorRateBound_append checked_left_middle_rate
    (exteriorRateBound_append
      (exteriorRateBound_append first_joint_middle_rate next_joint_middle_rate)
      checked_next_middle_rate)

end Favard
