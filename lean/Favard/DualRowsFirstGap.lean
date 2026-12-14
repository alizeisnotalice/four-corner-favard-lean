import Favard.DualRowsVerified
import Favard.DualRows209

/-! The first uncovered interval between consecutive range-growth templates
is covered by the two adjacent checked second-moment rows. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

/-- Uniform second spatial moment over the complete gap around u=6/5. -/
theorem inverseSquareFirstGap {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (1727/4320:ℝ) (1729/4320), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  let r : Bool → Template := fun d => if d then row209 else row208
  have hr : ∀ d, Checked (r d) := by
    rintro (_|_)
    · exact row208_checked
    · exact row209_checked
  apply family r hr _ _ hε hε'
  intro z hz
  rcases le_total z (2/5) with hm|hm
  · refine ⟨false,?_⟩
    change 1727 ≤ (1440:ℝ)*(3*z) ∧ (1440:ℝ)*(3*z) ≤ 1728
    constructor <;> linarith [hz.1]
  · refine ⟨true,?_⟩
    change 1728 ≤ (1440:ℝ)*(3*z) ∧ (1440:ℝ)*(3*z) ≤ 1729
    constructor <;> linarith [hz.2]

end Favard.DualRows
