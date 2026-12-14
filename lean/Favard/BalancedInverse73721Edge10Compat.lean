import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge10_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 320 8 = true := by
  decide +kernel
private theorem cell73721_edge10_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 328 8 = true := by
  decide +kernel
private theorem cell73721_edge10_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 336 8 = true := by
  decide +kernel
private theorem cell73721_edge10_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 344 8 = true := by
  decide +kernel

theorem cell73721_edge10 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 320 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=320) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=320) (a:=8) (b:=8) cell73721_edge10_0 cell73721_edge10_1)
    (checkRange_join (t:=test) (l:=336) (a:=8) (b:=8) cell73721_edge10_2 cell73721_edge10_3)
#print axioms cell73721_edge10
end Favard.BalancedEndpointInverse
