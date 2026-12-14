import Favard.RefinedThirdGapTail
import Favard.J3InverseToRefinedRate
import Favard.CertifiedAdjacentRates
import Favard.CoarseTangent276440.Certificate

/-! Extend the checked refined tail by adjoining exact spatial moments. -/
noncomputable section
namespace Favard

private theorem checkedTailCell276440 : exteriorRateBound ((6911/6913)) ((49145/49159)) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 184320) (lower := 276440)
    (upper := (2211525/8)) (rate := 119097/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact J3InverseJoin.restrict le_rfl (by norm_num)
    (@CoarseTangent276440.inverseMoment ε he he')

theorem refined_gap_three_extended_tail_rate :
    exteriorRateBound ((6911/6913)) (138221/138259) :=
  (exteriorRateBound_append checkedTailCell276440 refined_gap_three_tail_rate)

#print axioms refined_gap_three_extended_tail_rate

end Favard
