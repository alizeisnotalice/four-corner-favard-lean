import Favard.DualRowsVerified
import Favard.DualRows210
import Favard.DualRows211

/-! The second gap between the range-growth templates is covered by two
adjacent checked second-moment rows. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

/-- Uniform second spatial moment over the gap with scaled slope endpoints
1818/4320 and 1820/4320. -/
theorem inverseSquareSecondGap {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (1818/4320:ℝ) (1820/4320), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  let r : Bool → Template := fun d => if d then row211 else row210
  have hr : ∀ d, Checked (r d) := by
    rintro (_|_)
    · exact row210_checked
    · exact row211_checked
  apply family r hr _ _ hε hε'
  intro z hz
  rcases le_total z (1819/4320) with hm|hm
  · refine ⟨false,?_⟩
    change (1818:ℝ) ≤ (1440:ℝ)*(3*z) ∧ (1440:ℝ)*(3*z) ≤ 1819
    constructor <;> linarith [hz.1]
  · refine ⟨true,?_⟩
    change (1819:ℝ) ≤ (1440:ℝ)*(3*z) ∧ (1440:ℝ)*(3*z) ≤ 1820
    constructor <;> linarith [hz.2]

end Favard.DualRows
