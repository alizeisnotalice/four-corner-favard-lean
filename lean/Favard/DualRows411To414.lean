import Favard.DualRowsVerified
import Favard.DualRowsShard411
import Favard.DualRowsShard412
import Favard.DualRowsShard413
import Favard.DualRowsShard414

/-! The exact consecutive p=2 archive cells 411–414 in the z chart. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

theorem inverseSquareRows411To414 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (14798/34560:ℝ) (14802/34560), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  let r : Fin 4 → Template := fun i => if i.val = 0 then row411Sharded
    else if i.val = 1 then row412Sharded else if i.val = 2 then row413Sharded else row414Sharded
  have hr : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row411Sharded_checked
    · exact row412Sharded_checked
    · exact row413Sharded_checked
    · exact row414Sharded_checked
  apply family r hr _ _ hε hε'
  intro z hz
  by_cases h₁ : z ≤ (14799/34560:ℝ)
  · refine ⟨0,?_⟩
    change (14798:ℝ) ≤ 11520*(3*z) ∧ 11520*(3*z) ≤ 14799
    constructor <;> linarith [hz.1]
  by_cases h₂ : z ≤ (14800/34560:ℝ)
  · refine ⟨1,?_⟩
    change (14799:ℝ) ≤ 11520*(3*z) ∧ 11520*(3*z) ≤ 14800
    constructor <;> linarith
  by_cases h₃ : z ≤ (14801/34560:ℝ)
  · refine ⟨2,?_⟩
    change (14800:ℝ) ≤ 11520*(3*z) ∧ 11520*(3*z) ≤ 14801
    constructor <;> linarith
  · refine ⟨3,?_⟩
    change (14801:ℝ) ≤ 11520*(3*z) ∧ 11520*(3*z) ≤ 14802
    constructor <;> linarith [hz.2]

end Favard.DualRows
