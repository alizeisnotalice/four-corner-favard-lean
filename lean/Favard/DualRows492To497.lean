import Favard.DualRowsVerified
import Favard.DualRowsShard492
import Favard.DualRowsShard493
import Favard.DualRowsShard494
import Favard.DualRowsShard495
import Favard.DualRowsShard496
import Favard.DualRowsShard497

/-! The exact consecutive p=2 archive cells 492–497 in the z chart. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

theorem inverseSquareRows492To497 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (34498/69120:ℝ) (34504/69120), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  let r : Fin 6 → Template := fun i => if i.val = 0 then row492Sharded
    else if i.val = 1 then row493Sharded else if i.val = 2 then row494Sharded
    else if i.val = 3 then row495Sharded else if i.val = 4 then row496Sharded else row497Sharded
  have hr : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row492Sharded_checked
    · exact row493Sharded_checked
    · exact row494Sharded_checked
    · exact row495Sharded_checked
    · exact row496Sharded_checked
    · exact row497Sharded_checked
  apply family r hr _ _ hε hε'
  intro z hz
  by_cases h₁ : z ≤ (34499/69120:ℝ)
  · refine ⟨0,?_⟩
    change (34498:ℝ) ≤ 23040*(3*z) ∧ 23040*(3*z) ≤ 34499
    constructor <;> linarith [hz.1]
  by_cases h₂ : z ≤ (34500/69120:ℝ)
  · refine ⟨1,?_⟩
    change (34499:ℝ) ≤ 23040*(3*z) ∧ 23040*(3*z) ≤ 34500
    constructor <;> linarith
  by_cases h₃ : z ≤ (34501/69120:ℝ)
  · refine ⟨2,?_⟩
    change (34500:ℝ) ≤ 23040*(3*z) ∧ 23040*(3*z) ≤ 34501
    constructor <;> linarith
  by_cases h₄ : z ≤ (34502/69120:ℝ)
  · refine ⟨3,?_⟩
    change (34501:ℝ) ≤ 23040*(3*z) ∧ 23040*(3*z) ≤ 34502
    constructor <;> linarith
  by_cases h₅ : z ≤ (34503/69120:ℝ)
  · refine ⟨4,?_⟩
    change (34502:ℝ) ≤ 23040*(3*z) ∧ 23040*(3*z) ≤ 34503
    constructor <;> linarith
  · refine ⟨5,?_⟩
    change (34503:ℝ) ≤ 23040*(3*z) ∧ 23040*(3*z) ≤ 34504
    constructor <;> linarith [hz.2]

end Favard.DualRows
