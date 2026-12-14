import Favard.DualRowsVerified
import Favard.DualRows212Packed
import Favard.DualRows213Packed
import Favard.DualRows214Packed

/-! The third gap is covered by the three adjacent checked second-moment rows. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

/-- Uniform second spatial moment on the closed third gap. -/
theorem inverseSquareThirdGap {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (1828/4320:ℝ) (1831/4320), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  let r : Fin 3 → Template := fun i => if i.val = 0 then row212Packed
    else if i.val = 1 then row213Packed else row214Packed
  have hr : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row212Packed_checked
    · exact row213Packed_checked
    · exact row214Packed_checked
  apply family r hr _ _ hε hε'
  intro z hz
  by_cases h₁ : z ≤ (1829/4320:ℝ)
  · refine ⟨0,?_⟩
    change (1828:ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1829
    constructor <;> linarith [hz.1]
  · by_cases h₂ : z ≤ (1830/4320:ℝ)
    · refine ⟨1,?_⟩
      change (1829:ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1830
      constructor <;> linarith
    · refine ⟨2,?_⟩
      change (1830:ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1831
      constructor <;> linarith [hz.2]

end Favard.DualRows
