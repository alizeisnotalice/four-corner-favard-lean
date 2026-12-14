import Favard.J3Inverse61407
import Favard.CoarseTangent122816.Certificate

/-! Append the exact [122816, 122817] row at the next J3 endpoint. -/
noncomputable section
open Set MeasureTheory
namespace Favard.J3InverseJoin

theorem inverseMoment122816On {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    InverseMomentOn ε 368640 552672 (1105353/2) (118839/100000) := by
  obtain ⟨K,hK,hrow⟩ := CoarseTangent122816.inverseMoment hε hε'
  refine ⟨K,hK,?_⟩
  intro z hz n
  change (552672:ℝ) ≤ (368640:ℝ)*(3*z) ∧
    (368640:ℝ)*(3*z) ≤ (1105353/2:ℝ) at hz
  have hscale : 2*((368640:ℝ)*(3*z)) = 9*((81920:ℝ)*(3*z)) := by ring
  have hz' : (81920:ℝ)*(3*z) ∈ Icc (122816:ℝ) 122817 := by
    constructor <;> nlinarith only [hz.1, hz.2, hscale]
  obtain ⟨hint,hbound⟩ := hrow z (by simpa using hz') n
  exact ⟨hint,hbound⟩

theorem inverseMomentThrough122816 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    InverseMomentOn ε 368640 552620 (1105353/2) (119098/100000) := by
  have newRow := increaseRate (ρ := (118839/100000:ℝ))
    (σ := (119098/100000:ℝ)) (by norm_num) (by norm_num)
    (inverseMoment122816On hε hε')
  exact join (by norm_num) (by norm_num)
    (inverseMomentThrough61407 hε hε') newRow

#print axioms inverseMoment122816On
#print axioms inverseMomentThrough122816
end Favard.J3InverseJoin
