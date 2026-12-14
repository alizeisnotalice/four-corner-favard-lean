import Favard.BalancedInverse73720DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73720_edge16_0 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 512 8 = true := by
  decide +kernel
private theorem cell73720_edge16_1 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 520 8 = true := by
  decide +kernel
private theorem cell73720_edge16_2 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 528 8 = true := by
  decide +kernel
private theorem cell73720_edge16_3 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 536 8 = true := by
  decide +kernel

theorem cell73720_edge16 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 512 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=512) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=512) (a:=8) (b:=8) cell73720_edge16_0 cell73720_edge16_1)
    (checkRange_join (t:=test) (l:=528) (a:=8) (b:=8) cell73720_edge16_2 cell73720_edge16_3)
#print axioms cell73720_edge16
end Favard.BalancedEndpointInverse
