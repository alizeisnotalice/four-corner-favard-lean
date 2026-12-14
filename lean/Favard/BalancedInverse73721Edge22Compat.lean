import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge22_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 704 8 = true := by
  decide +kernel
private theorem cell73721_edge22_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 712 8 = true := by
  decide +kernel
private theorem cell73721_edge22_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 720 8 = true := by
  decide +kernel
private theorem cell73721_edge22_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 728 8 = true := by
  decide +kernel

theorem cell73721_edge22 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 704 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=704) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=704) (a:=8) (b:=8) cell73721_edge22_0 cell73721_edge22_1)
    (checkRange_join (t:=test) (l:=720) (a:=8) (b:=8) cell73721_edge22_2 cell73721_edge22_3)
#print axioms cell73721_edge22
end Favard.BalancedEndpointInverse
