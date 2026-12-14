import Favard.J3Inverse122817
import Favard.RefinedChosenExterior

/-! The proved third-gap spatial moment yields the matching actual exterior rate. -/
noncomputable section
open Set MeasureTheory
namespace Favard

theorem refined_gap_three_prefix_spatial :
    refinedSpatialInverseInput (27631/27665) (61409/61471) := by
  apply refinedSpatialInverseInput_of_frozen (by norm_num) (by norm_num) (by norm_num)
  intro e he
  obtain ⟨K,hK,hbound⟩ := J3InverseJoin.inverseMomentThrough122817 he.1 he.2
  refine ⟨K,hK,?_⟩
  intro z hz n
  have hz' : (368640:ℝ)*(3*z) ∈ Icc (552620:ℝ) (552681) := by
    change (27631/27665)/(1+27631/27665) ≤ z ∧
      z ≤ (61409/61471)/(1+61409/61471) at hz
    constructor
    · have hlow : (552620:ℝ)/(368640*3) = (27631/27665)/(1+27631/27665) := by norm_num
      nlinarith only [hz.1, hlow]
    · have hupp : (552681:ℝ)/(368640*3) = (61409/61471)/(1+61409/61471) := by norm_num
      nlinarith only [hz.2, hupp]
  obtain ⟨hint,hb⟩ := hbound z (by simpa using hz') n
  have hgrowth : (119098:ℝ)/100000 ≤ refinedRho := by
    norm_num [refinedRho]
  have hpow : ((119098:ℝ)/100000)^n ≤ refinedRho^n :=
    pow_le_pow_left₀ (by norm_num) hgrowth n
  exact ⟨hint, hb.trans (mul_le_mul_of_nonneg_left hpow hK)⟩

theorem refined_gap_three_prefix_rate :
    exteriorRateBound (27631/27665) (61409/61471) := by
  apply refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
  exact refined_gap_three_prefix_spatial

#print axioms refined_gap_three_prefix_spatial
#print axioms refined_gap_three_prefix_rate
end Favard
