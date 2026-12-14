import Favard.J3InverseJoin
import Favard.CoarseTangent42982.Certificate

/-! The original lower endpoint through the second reduced-grid inverse witness. -/
noncomputable section
open Set MeasureTheory
namespace Favard.J3InverseJoin

theorem inverseMomentThrough42982 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ z ∈ {z : ℝ | (368640:ℝ) * (3*z) ∈ Icc (552620:ℝ) (3868470/7)}, ∀ n : ℕ,
        IntegrableOn (fun x => (frozenTail n z x)⁻¹ ^ (17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
        (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹ ^ (17/8:ℝ)) ≤
          K * ((119029:ℝ)/100000) ^ n :=
  extendThrough42982 hε hε' (CoarseTangent42982.inverseMoment hε hε')

#print axioms inverseMomentThrough42982
end Favard.J3InverseJoin
