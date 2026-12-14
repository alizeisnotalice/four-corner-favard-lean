import Favard.AdjacentDualPrefix
import Favard.DualRowsShard304
import Favard.DualRowsShard305
import Favard.DualRowsShard306
import Favard.DualRowsShard307
import Favard.DualRowsShard308
import Favard.DualRowsShard309
import Favard.DualRowsShard310
import Favard.DualRowsShard311
import Favard.DualRowsShard312
import Favard.DualRowsShard313
import Favard.DualRowsShard314
import Favard.DualRowsShard315
import Favard.DualRowsShard316
import Favard.DualRowsShard317

/-! Consecutive same-mesh archived cells extracted for the middle-12 cover. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_Middle12Mesh2880Rows304To317 :
    spatialInverseSquareBound (263/540) (2111/4320) := by
  let r : Fin 14 → Template := ![row304Sharded, row305Sharded, row306Sharded, row307Sharded, row308Sharded, row309Sharded, row310Sharded, row311Sharded, row312Sharded, row313Sharded, row314Sharded, row315Sharded, row316Sharded, row317Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row304Sharded_checked
    · exact row305Sharded_checked
    · exact row306Sharded_checked
    · exact row307Sharded_checked
    · exact row308Sharded_checked
    · exact row309Sharded_checked
    · exact row310Sharded_checked
    · exact row311Sharded_checked
    · exact row312Sharded_checked
    · exact row313Sharded_checked
    · exact row314Sharded_checked
    · exact row315Sharded_checked
    · exact row316Sharded_checked
    · exact row317Sharded_checked
  have hs : ∀ i, (r i).R = 2880 ∧ (r i).A = 4208 + i.val ∧
      (r i).B = 4208 + i.val + 1 := by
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
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 2880 4208 13 (by decide) r hc hs
  change spatialInverseSquareBound ((4208:ℝ)/(3*2880))
    ((4208+13+1)/(3*2880)) at h
  rw [show (4208:ℝ)/(3*2880) = 263/540 by norm_num,
      show (4208+13+1:ℝ)/(3*2880) = 2111/4320 by norm_num] at h
  exact @h

end Favard
