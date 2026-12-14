import Favard.AdjacentDualPrefix
import Favard.DualRowsShard579
import Favard.DualRowsShard580
import Favard.DualRowsShard581
import Favard.DualRowsShard582
import Favard.DualRowsShard583
import Favard.DualRowsShard584

/-! The six consecutive exact p=2 archive cells 579–584. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_rows579_584 :
    spatialInverseSquareBound (6899/13824) (68993/138240) := by
  let r : Fin 6 → Template :=
    ![row579Sharded, row580Sharded, row581Sharded, row582Sharded, row583Sharded, row584Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row579Sharded_checked
    · exact row580Sharded_checked
    · exact row581Sharded_checked
    · exact row582Sharded_checked
    · exact row583Sharded_checked
    · exact row584Sharded_checked
  have hs : ∀ i, (r i).R = 92160 ∧ (r i).A = 137980 + i.val ∧
      (r i).B = 137980 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 92160 137980 5 (by decide) r hc hs
  change spatialInverseSquareBound ((137980 : ℝ)/(3*92160))
    ((137980+5+1)/(3*92160)) at h
  rw [show (137980 : ℝ)/(3*92160) = 6899/13824 by norm_num,
      show (137980+5+1 : ℝ)/(3*92160) = 68993/138240 by norm_num] at h
  exact @h

end Favard
