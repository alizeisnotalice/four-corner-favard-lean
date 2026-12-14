import Favard.J3Inverse122817
import Favard.J3InverseToRefinedRate
import Favard.CoarseTangent184227.Certificate
import Favard.CoarseTangent184228.Certificate
import Favard.CoarseTangent368458.Certificate
import Favard.CoarseTangent331613.Certificate
import Favard.CoarseTangent331614.Certificate

/-! Join exact third-gap spatial moments on the original parameter mesh. -/
noncomputable section
namespace Favard.J3InverseJoin

private theorem initial {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    InverseMomentOn ε 368640 552620 552681 (1191/1000) :=
  increaseRate (by norm_num) (by norm_num) (inverseMomentThrough122817 he he')

private theorem through184227 {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    InverseMomentOn ε 368640 552620 552684 (1191/1000) :=
  appendRescaled (sourceGrid := 122880) (a := 184227) (b := 184228) (ρ := 119063/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (initial he he') (CoarseTangent184227.inverseMoment he he')

private theorem through184228 {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    InverseMomentOn ε 368640 552620 552687 (1191/1000) :=
  appendRescaled (sourceGrid := 122880) (a := 184228) (b := 184229) (ρ := 119099/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (through184227 he he') (CoarseTangent184228.inverseMoment he he')

private theorem through368458 {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    InverseMomentOn ε 368640 552620 (1105377/2) (1191/1000) :=
  appendRescaled (sourceGrid := 245760) (a := 368458) (b := 368459) (ρ := 119060/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (through184228 he he') (CoarseTangent368458.inverseMoment he he')

private theorem through331613 {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    InverseMomentOn ε 368640 552620 552690 (1191/1000) :=
  appendRescaled (sourceGrid := 221184) (a := 331613) (b := 331614) (ρ := 118990/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (through368458 he he') (CoarseTangent331613.inverseMoment he he')

private theorem through331614 {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    InverseMomentOn ε 368640 552620 (1658075/3) (1191/1000) :=
  appendRescaled (sourceGrid := 221184) (a := 331614) (b := 331615) (ρ := 119098/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (through331613 he he') (CoarseTangent331614.inverseMoment he he')

end Favard.J3InverseJoin

namespace Favard

theorem refined_gap_three_extended_prefix_rate : exteriorRateBound ((27631/27665)) ((331615/331937)) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  apply J3InverseJoin.refinedInput_of_coordinate (grid := 368640) (lower := 552620)
    (upper := (1658075/3)) (rate := 1191/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [refinedRho])
  intro ε he he'
  exact J3InverseJoin.through331614 he he'

#print axioms refined_gap_three_extended_prefix_rate

end Favard
