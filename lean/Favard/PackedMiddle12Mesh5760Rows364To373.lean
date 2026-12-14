import Favard.AdjacentDualPrefix
import Favard.DualRowsShard364
import Favard.DualRowsShard365
import Favard.DualRowsShard366
import Favard.DualRowsShard367
import Favard.DualRowsShard368
import Favard.DualRowsShard369
import Favard.DualRowsShard370
import Favard.DualRowsShard371
import Favard.DualRowsShard372
import Favard.DualRowsShard373

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh5760Rows364To373 :
    spatialInverseSquareBound (31/64) (419/864) := by
  let r : Fin 10 → Template := ![row364Sharded, row365Sharded, row366Sharded, row367Sharded, row368Sharded, row369Sharded, row370Sharded, row371Sharded, row372Sharded, row373Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row364Sharded_checked
    · exact row365Sharded_checked
    · exact row366Sharded_checked
    · exact row367Sharded_checked
    · exact row368Sharded_checked
    · exact row369Sharded_checked
    · exact row370Sharded_checked
    · exact row371Sharded_checked
    · exact row372Sharded_checked
    · exact row373Sharded_checked
  have hs : ∀ i, (r i).R = 5760 ∧ (r i).A = 8370 + i.val ∧
      (r i).B = 8370 + i.val + 1 := by
    intro i
    fin_cases i
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 5760 8370 9 (by decide) r hc hs
  change spatialInverseSquareBound ((8370:ℝ)/(3*5760))
    ((8370+9+1)/(3*5760)) at h
  rw [show (8370:ℝ)/(3*5760) = 31/64 by norm_num,
      show (8370+9+1:ℝ)/(3*5760) = 419/864 by norm_num] at h
  exact @h

end Favard
