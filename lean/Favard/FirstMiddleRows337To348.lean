import Favard.AdjacentDualPrefix
import Favard.CertifiedAdjacentRates
import Favard.DualRowsShard337
import Favard.DualRowsShard338
import Favard.DualRowsShard339
import Favard.DualRowsShard340
import Favard.DualRowsShard341
import Favard.DualRowsShard342
import Favard.DualRowsShard343
import Favard.DualRowsShard344
import Favard.DualRowsShard345
import Favard.DualRowsShard346
import Favard.DualRowsShard347
import Favard.DualRowsShard348

/-! Exact consecutive original p=2 archive rows 337–348 for the shortened first middle residual. -/
noncomputable section
namespace Favard
open DualRows

private def firstRows337To348_rows : Fin 12 → Template := ![row337Sharded,row338Sharded,row339Sharded,row340Sharded,row341Sharded,row342Sharded,row343Sharded,row344Sharded,row345Sharded,row346Sharded,row347Sharded,row348Sharded]
private theorem firstRows337To348_checked (i : Fin 12) : Checked (firstRows337To348_rows i) := by
  fin_cases i
  · exact row337Sharded_checked
  · exact row338Sharded_checked
  · exact row339Sharded_checked
  · exact row340Sharded_checked
  · exact row341Sharded_checked
  · exact row342Sharded_checked
  · exact row343Sharded_checked
  · exact row344Sharded_checked
  · exact row345Sharded_checked
  · exact row346Sharded_checked
  · exact row347Sharded_checked
  · exact row348Sharded_checked
private theorem firstRows337To348_match (i : Fin 12) :
    (firstRows337To348_rows i).R = 5760 ∧ (firstRows337To348_rows i).A = 7413 + i.val ∧
      (firstRows337To348_rows i).B = 7413 + i.val + 1 := by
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

theorem spatialInverseSquareBound_firstRows337To348 :
    spatialInverseSquareBound (2471/5760) (55/128) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 5760 7413 11
    (by decide) firstRows337To348_rows firstRows337To348_checked firstRows337To348_match
  change spatialInverseSquareBound ((7413 : ℝ)/(3*5760))
    ((7413+11+1)/(3*5760)) at h
  rw [show (3*5760 : ℝ) = 17280 by norm_num] at h
  rw [show ((7413+11+1 : ℝ)/17280) = (55/128) by norm_num] at h
  rw [show (7413 : ℝ)/17280 = (2471/5760:ℝ) by norm_num] at h
  unfold spatialInverseSquareBound at h ⊢
  intro ε hε hε'
  exact h hε hε'

theorem rate_middle_first_337To348 :
    exteriorRateBound (2471/3289) (55/73) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    spatialInverseSquareBound_firstRows337To348
#print axioms rate_middle_first_337To348
end Favard
