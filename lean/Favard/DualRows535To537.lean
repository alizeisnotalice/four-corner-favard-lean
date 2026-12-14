import Favard.DualRowsVerified
import Favard.DualRowsShard535
import Favard.DualRowsShard536
import Favard.DualRowsShard537

/-! Three consecutive square-moment archive cells on the 46080 mesh. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

theorem inverseSquareRows535To537 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (68993/138240:ℝ) (68996/138240), ∀ n : ℕ,
      IntegrableOn (fun x => (frozenTail n z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^n := by
  let r : Fin 3 → Template := ![row535Sharded, row536Sharded, row537Sharded]
  have hr : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row535Sharded_checked
    · exact row536Sharded_checked
    · exact row537Sharded_checked
  apply family r hr _ _ hε hε'
  intro z hz
  by_cases h₁ : z ≤ (68994/138240:ℝ)
  · refine ⟨0, ?_⟩
    change (68993:ℝ) ≤ 46080*(3*z) ∧ 46080*(3*z) ≤ 68994
    constructor <;> linarith [hz.1]
  by_cases h₂ : z ≤ (68995/138240:ℝ)
  · refine ⟨1, ?_⟩
    change (68994:ℝ) ≤ 46080*(3*z) ∧ 46080*(3*z) ≤ 68995
    constructor <;> linarith
  · refine ⟨2, ?_⟩
    change (68995:ℝ) ≤ 46080*(3*z) ∧ 46080*(3*z) ≤ 68996
    constructor <;> linarith [hz.2]

end Favard.DualRows
