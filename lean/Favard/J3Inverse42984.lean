import Favard.J3Inverse42982
import Favard.CoarseTangent42983.Certificate
import Favard.CoarseTangent42984.Certificate

/-! Append two verified reduced-grid cells to the contiguous third-gap interval. -/
noncomputable section
open Set MeasureTheory
namespace Favard.J3InverseJoin

private theorem toOriginalGrid {ε lo hi ρ : ℝ}
    (cert : InverseMomentOn ε 28672 lo hi ρ) :
    InverseMomentOn ε 368640 ((90/7)*lo) ((90/7)*hi) ρ := by
  obtain ⟨K, hK, cert⟩ := cert
  refine ⟨K, hK, ?_⟩
  intro z hz n
  change (90/7:ℝ)*lo ≤ (368640:ℝ)*(3*z) ∧
    (368640:ℝ)*(3*z) ≤ (90/7:ℝ)*hi at hz
  apply cert z _ n
  change lo ≤ (28672:ℝ)*(3*z) ∧ (28672:ℝ)*(3*z) ≤ hi
  constructor <;> linarith only [hz.1, hz.2]

theorem inverseMomentThrough42984 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ z ∈ {z : ℝ | (368640:ℝ)*(3*z) ∈ Icc (552620:ℝ) (3868650/7)}, ∀ n : ℕ,
        IntegrableOn (fun x => (frozenTail n z x)⁻¹ ^ (17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
        (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹ ^ (17/8:ℝ)) ≤
          K * ((119098:ℝ)/100000) ^ n := by
  have first : InverseMomentOn ε 368640 552620 (3868470/7) (119098/100000) := by
    exact increaseRate (ρ := (119029/100000:ℝ)) (by norm_num) (by norm_num)
      (inverseMomentThrough42982 hε hε')
  have middle : InverseMomentOn ε 28672 42983 42984 (119098/100000) := by
    exact increaseRate (ρ := (119018/100000:ℝ)) (by norm_num) (by norm_num)
      (CoarseTangent42983.inverseMoment hε hε')
  have last : InverseMomentOn ε 28672 42984 42985 (119098/100000) :=
    CoarseTangent42984.inverseMoment hε hε'
  have nextSegment := toOriginalGrid (join (by norm_num) le_rfl middle last)
  rw [show (90/7:ℝ)*42983 = 3868470/7 by norm_num,
    show (90/7:ℝ)*42985 = 3868650/7 by norm_num] at nextSegment
  exact join (by norm_num) le_rfl first nextSegment

theorem rateThrough42984_lt_common : (119098/100000:ℝ) < 1191/1000 := by norm_num

#print axioms inverseMomentThrough42984
#print axioms rateThrough42984_lt_common
end Favard.J3InverseJoin
