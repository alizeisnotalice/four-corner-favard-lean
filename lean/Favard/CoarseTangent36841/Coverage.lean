import Favard.CoarseTangent36841.Certificate

/-! Apply the reduced-grid profile to the first ten archived cells of the third gap. -/
noncomputable section
open Set MeasureTheory
namespace Favard.CoarseTangent36841

theorem firstTenInverseMoment {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ {z : ℝ | (368640:ℝ)*(3*z) ∈ Icc (552620:ℝ) 552630}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ K*((119029:ℝ)/100000)^b := by
  obtain ⟨K,hK,h⟩ := inverseMoment hε hε'
  refine ⟨K,hK,?_⟩
  intro z hz b
  change (368640:ℝ)*(3*z) ∈ Icc (552620:ℝ) 552630 at hz
  apply h z _ b
  change (24576:ℝ)*(3*z) ∈ Icc (36841:ℝ) 36842
  constructor <;> linarith [hz.1,hz.2]

theorem commonRateComparison : (119029/100000:ℝ) < 1191/1000 := by norm_num

#print axioms firstTenInverseMoment
end Favard.CoarseTangent36841
