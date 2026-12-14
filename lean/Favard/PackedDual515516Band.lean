import Favard.DualRowsVerified
import Favard.DualRowsShard515
import Favard.DualRowsShard516

/-! The two contiguous exterior cells 515–516, with one uniform constant. -/
noncomputable section
open MeasureTheory Set

namespace Favard.DualRows

theorem inverseSquareBand515516 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (59232/138240:ℝ) (59234/138240), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  let r : Fin 2 → Template := fun i => if i.val = 0 then row515Sharded else row516Sharded
  have hr (i : Fin 2) : Checked (r i) := by
    fin_cases i
    · exact row515Sharded_checked
    · exact row516Sharded_checked
  apply family r hr _ _ hε hε'
  intro z hz
  by_cases h : z ≤ (59233/138240:ℝ)
  · refine ⟨0, ?_⟩
    change (59232:ℝ) ≤ 46080*(3*z) ∧ 46080*(3*z) ≤ 59233
    constructor <;> linarith [hz.1]
  · refine ⟨1, ?_⟩
    change (59233:ℝ) ≤ 46080*(3*z) ∧ 46080*(3*z) ≤ 59234
    constructor <;> linarith [hz.2]

#print axioms row515Sharded_checked
#print axioms row516Sharded_checked
#print axioms inverseSquareBand515516

end Favard.DualRows
