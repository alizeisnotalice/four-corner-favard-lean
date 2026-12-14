import Favard.CertifiedMesh11520Prefix
import Favard.DualRowsShard451

/-! Initial covered cell on the 23040 mesh. -/
noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_row451 : spatialInverseSquareBound (29604/69120) (29605/69120) := by
  let r : Fin 1 → Template := fun _ => row451Sharded
  have hc : ∀ i, Checked (r i) := fun _ => row451Sharded_checked
  have hs : ∀ i, (r i).R = 23040 ∧ (r i).A = 29604+i.val ∧ (r i).B = 29604+i.val+1 := by
    intro i
    fin_cases i
    exact ⟨rfl,rfl,rfl⟩
  have h := @spatialInverseSquareBound_of_consecutive_rows 23040 29604 0 (by decide) r hc hs
  change spatialInverseSquareBound ((29604 : ℝ)/(3*23040)) ((29604+0+1)/(3*23040)) at h
  rw [show (29604 : ℝ)/(3*23040)=29604/69120 by norm_num,
      show (29604+0+1 : ℝ)/(3*23040)=29605/69120 by norm_num] at h
  exact @h

theorem certified_rate_mesh23040Head : exteriorRateBound (2467/3293) (5921/7903) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_row451

theorem certified_slopeOrderThrough_5921_7903 : slopeOrderThrough (5921/7903) :=
  slopeOrderThrough_append (a:=2467/3293) (by norm_num) (by norm_num) (by norm_num)
    certified_slopeOrderThrough_2467_3293 certified_rate_mesh23040Head

theorem rate_certifiedPrefixThrough_5921_7903 {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (5921/7903) :=
  exteriorRateBound_append (rate_certifiedPrefixThrough_2467_3293 hc) certified_rate_mesh23040Head

end Favard
