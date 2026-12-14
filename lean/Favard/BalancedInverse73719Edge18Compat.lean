import Favard.BalancedInverse73719DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73719_edge18_0 : checkRange (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ))) 576 8 = true := by
  decide +kernel
private theorem cell73719_edge18_1 : checkRange (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ))) 584 8 = true := by
  decide +kernel
private theorem cell73719_edge18_2 : checkRange (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ))) 592 8 = true := by
  decide +kernel
private theorem cell73719_edge18_3 : checkRange (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ))) 600 8 = true := by
  decide +kernel

theorem cell73719_edge18 : checkRange (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ))) 576 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=576) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=576) (a:=8) (b:=8) cell73719_edge18_0 cell73719_edge18_1)
    (checkRange_join (t:=test) (l:=592) (a:=8) (b:=8) cell73719_edge18_2 cell73719_edge18_3)
#print axioms cell73719_edge18
end Favard.BalancedEndpointInverse
