import Favard.CertifiedMesh23040Head
import Favard.DualRowsShard452
import Favard.DualRowsShard453
import Favard.DualRowsShard454
import Favard.DualRowsShard455
import Favard.DualRowsShard456
import Favard.DualRowsShard457
import Favard.DualRowsShard458
import Favard.DualRowsShard459
import Favard.DualRowsShard460
import Favard.DualRowsShard461
import Favard.DualRowsShard462

/-! The next 11 consecutive covered cells on the 23040 mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_rows452_462 :
    spatialInverseSquareBound (29605/69120) (29616/69120) := by
  let r : Fin 11 → Template := ![
    row452Sharded, row453Sharded, row454Sharded, row455Sharded,
    row456Sharded, row457Sharded, row458Sharded, row459Sharded,
    row460Sharded, row461Sharded, row462Sharded]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row452Sharded_checked
    · exact row453Sharded_checked
    · exact row454Sharded_checked
    · exact row455Sharded_checked
    · exact row456Sharded_checked
    · exact row457Sharded_checked
    · exact row458Sharded_checked
    · exact row459Sharded_checked
    · exact row460Sharded_checked
    · exact row461Sharded_checked
    · exact row462Sharded_checked
  have hs : ∀ i, (r i).R = 23040 ∧ (r i).A = 29605+i.val ∧ (r i).B = 29605+i.val+1 := by
    intro i
    fin_cases i <;> exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 23040 29605 10 (by decide) r hc hs
  change spatialInverseSquareBound ((29605 : ℝ)/(3*23040)) ((29605+10+1)/(3*23040)) at h
  rw [show (29605 : ℝ)/(3*23040)=29605/69120 by norm_num,
      show (29605+10+1 : ℝ)/(3*23040)=29616/69120 by norm_num] at h
  exact @h

theorem certified_rate_mesh23040Rows452To462 : exteriorRateBound (5921/7903) (617/823) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_rows452_462

theorem certified_slopeOrderThrough_617_823 : slopeOrderThrough (617/823) :=
  slopeOrderThrough_append (a:=5921/7903) (by norm_num) (by norm_num) (by norm_num)
    certified_slopeOrderThrough_5921_7903 certified_rate_mesh23040Rows452To462

theorem rate_certifiedPrefixThrough_617_823 {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (617/823) :=
  exteriorRateBound_append (rate_certifiedPrefixThrough_5921_7903 hc) certified_rate_mesh23040Rows452To462

end Favard
