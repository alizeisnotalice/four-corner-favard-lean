import Favard.CoarseTangent196580.Certificate
import Favard.RefinedChosenExterior

/-! The final checked spatial cell of the third delayed gap. -/
noncomputable section
open Set MeasureTheory
namespace Favard

theorem refined_gap_three_tail_spatial :
    refinedSpatialInverseInput (49145/49159) (138221/138259) := by
  apply refinedSpatialInverseInput_of_frozen (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨K,hK,hbound⟩ := CoarseTangent196580.inverseMoment hε.1 hε.2
  refine ⟨K,hK,?_⟩
  intro z hz n
  have hcell : (131072:ℝ)*(3*z) ∈ Icc (196580:ℝ) 196581 := by
    change (49145/49159)/(1+49145/49159) ≤ z ∧
      z ≤ (138221/138259)/(1+138221/138259) at hz
    constructor
    · have hl : (196580:ℝ)/(131072*3) = (49145/49159)/(1+49145/49159) := by
        norm_num
      nlinarith only [hz.1,hl]
    · have hu : (138221/138259:ℝ)/(1+138221/138259) ≤ 196581/(131072*3) := by
        norm_num
      nlinarith only [hz.2,hu]
  obtain ⟨hint,hb⟩ := hbound z (by simpa using hcell) n
  have hrate : (118792:ℝ)/100000 ≤ refinedRho := by norm_num [refinedRho]
  exact ⟨hint,hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrate n) hK)⟩

theorem refined_gap_three_tail_rate :
    exteriorRateBound (49145/49159) (138221/138259) :=
  refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num)
    refined_gap_three_tail_spatial

#print axioms refined_gap_three_tail_rate
end Favard
