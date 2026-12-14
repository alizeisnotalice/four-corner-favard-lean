import Favard.RefinedThirdGapJointMiddle
import Favard.CoarseTangent98260.Certificate
import Favard.CoarseTangent122824.Certificate

/-! Extend the checked middle interval by adjoining exact spatial moments. -/
noncomputable section
namespace Favard

private theorem checkedMiddleCell98260 : exteriorRateBound ((24565/24587)) ((82907/82981)) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 65536) (lower := 98260)
    (upper := (2653024/27)) (rate := 118917/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact J3InverseJoin.restrict (by norm_num) (by norm_num)
    (@CoarseTangent98260.inverseMoment ε he he')

private theorem checkedMiddleCell122824 : exteriorRateBound ((15353/15367)) ((24565/24587)) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 81920) (lower := 122824)
    (upper := 122825) (rate := 118709/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact J3InverseJoin.restrict (by norm_num) (by norm_num)
    (@CoarseTangent122824.inverseMoment ε he he')

theorem refined_gap_three_middle_extended_rate :
    exteriorRateBound ((15353/15367)) ((2559/2561)) :=
  (exteriorRateBound_append checkedMiddleCell122824 (exteriorRateBound_append checkedMiddleCell98260 refined_gap_three_joint_middle_rate))

end Favard
