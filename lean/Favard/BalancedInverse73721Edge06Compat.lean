import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge06_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 192 8 = true := by
  decide +kernel
private theorem cell73721_edge06_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 200 8 = true := by
  decide +kernel
private theorem cell73721_edge06_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 208 8 = true := by
  decide +kernel
private theorem cell73721_edge06_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 216 8 = true := by
  decide +kernel

theorem cell73721_edge06 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 192 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=192) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=192) (a:=8) (b:=8) cell73721_edge06_0 cell73721_edge06_1)
    (checkRange_join (t:=test) (l:=208) (a:=8) (b:=8) cell73721_edge06_2 cell73721_edge06_3)
#print axioms cell73721_edge06
end Favard.BalancedEndpointInverse
