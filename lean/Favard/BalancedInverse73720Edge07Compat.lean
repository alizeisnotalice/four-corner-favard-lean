import Favard.BalancedInverse73720DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73720_edge07_0 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 224 8 = true := by
  decide +kernel
private theorem cell73720_edge07_1 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 232 8 = true := by
  decide +kernel
private theorem cell73720_edge07_2 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 240 8 = true := by
  decide +kernel
private theorem cell73720_edge07_3 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 248 8 = true := by
  decide +kernel

theorem cell73720_edge07 : checkRange (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 224 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=224) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=224) (a:=8) (b:=8) cell73720_edge07_0 cell73720_edge07_1)
    (checkRange_join (t:=test) (l:=240) (a:=8) (b:=8) cell73720_edge07_2 cell73720_edge07_3)
#print axioms cell73720_edge07
end Favard.BalancedEndpointInverse
