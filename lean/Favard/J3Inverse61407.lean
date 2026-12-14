import Favard.J3Inverse42984
import Favard.CoarseTangent61407.Certificate

/-! Append the exact [61407, 61408] row to the verified J3 inverse prefix. -/
noncomputable section
open Set MeasureTheory
namespace Favard.J3InverseJoin

theorem inverseMoment61407On {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    InverseMomentOn ε 368640 552663 552672 (119084/100000) := by
  obtain ⟨K,hK,hrow⟩ := CoarseTangent61407.inverseMoment hε hε'
  refine ⟨K,hK,?_⟩
  intro z hz n
  change (552663:ℝ) ≤ (368640:ℝ)*(3*z) ∧
    (368640:ℝ)*(3*z) ≤ 552672 at hz
  have hscale : (368640:ℝ)*(3*z) = 9*((40960:ℝ)*(3*z)) := by ring
  have hz' : (40960:ℝ)*(3*z) ∈ Icc (61407:ℝ) 61408 := by
    constructor <;> nlinarith only [hz.1, hz.2, hscale]
  obtain ⟨hint,hbound⟩ := hrow z (by simpa using hz') n
  exact ⟨hint,hbound⟩

theorem inverseMomentThrough61407 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    InverseMomentOn ε 368640 552620 552672 (119098/100000) := by
  have newRow := increaseRate (ρ := (119084/100000:ℝ))
    (σ := (119098/100000:ℝ)) (by norm_num) (by norm_num)
    (inverseMoment61407On hε hε')
  exact join (by norm_num) (by norm_num)
    (inverseMomentThrough42984 hε hε') newRow

#print axioms inverseMoment61407On
#print axioms inverseMomentThrough61407
end Favard.J3InverseJoin
