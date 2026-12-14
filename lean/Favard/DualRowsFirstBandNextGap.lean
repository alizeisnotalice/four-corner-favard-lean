import Favard.DualRowsVerified
import Favard.DualRows280Packed
import Favard.DualRows281Packed
import Favard.DualRows282Packed

/-! The first-band gap after u=41/32 is covered by three adjacent row boxes. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

/-- Uniform second spatial moment on the closed parameter interval. -/
theorem inverseSquareFirstBandNextGap {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (3690/8640:ℝ) (3693/8640), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  let r : Fin 3 → Template := fun i => if i.val = 0 then row280Packed
    else if i.val = 1 then row281Packed else row282Packed
  have hr : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row280Packed_checked
    · exact row281Packed_checked
    · exact row282Packed_checked
  apply family r hr _ _ hε hε'
  intro z hz
  by_cases h₁ : z ≤ (3691/8640:ℝ)
  · refine ⟨0,?_⟩
    change (3690:ℝ) ≤ 2880*(3*z) ∧ 2880*(3*z) ≤ 3691
    constructor <;> linarith [hz.1]
  · by_cases h₂ : z ≤ (3692/8640:ℝ)
    · refine ⟨1,?_⟩
      change (3691:ℝ) ≤ 2880*(3*z) ∧ 2880*(3*z) ≤ 3692
      constructor <;> linarith
    · refine ⟨2,?_⟩
      change (3692:ℝ) ≤ 2880*(3*z) ∧ 2880*(3*z) ≤ 3693
      constructor <;> linarith [hz.2]

end Favard.DualRows
