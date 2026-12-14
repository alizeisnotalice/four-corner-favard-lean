import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge00_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 0 8 = true := by
  decide +kernel
private theorem cell73721_edge00_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 8 8 = true := by
  decide +kernel
private theorem cell73721_edge00_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 16 8 = true := by
  decide +kernel
private theorem cell73721_edge00_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 24 8 = true := by
  decide +kernel

theorem cell73721_edge00 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 0 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=0) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=0) (a:=8) (b:=8) cell73721_edge00_0 cell73721_edge00_1)
    (checkRange_join (t:=test) (l:=16) (a:=8) (b:=8) cell73721_edge00_2 cell73721_edge00_3)
#print axioms cell73721_edge00
end Favard.BalancedEndpointInverse
