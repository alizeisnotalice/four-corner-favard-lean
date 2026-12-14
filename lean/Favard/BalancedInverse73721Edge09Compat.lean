import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge09_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 288 8 = true := by
  decide +kernel
private theorem cell73721_edge09_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 296 8 = true := by
  decide +kernel
private theorem cell73721_edge09_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 304 8 = true := by
  decide +kernel
private theorem cell73721_edge09_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 312 8 = true := by
  decide +kernel

theorem cell73721_edge09 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 288 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=288) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=288) (a:=8) (b:=8) cell73721_edge09_0 cell73721_edge09_1)
    (checkRange_join (t:=test) (l:=304) (a:=8) (b:=8) cell73721_edge09_2 cell73721_edge09_3)
#print axioms cell73721_edge09
end Favard.BalancedEndpointInverse
