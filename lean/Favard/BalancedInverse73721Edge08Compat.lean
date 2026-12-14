import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge08_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 256 8 = true := by
  decide +kernel
private theorem cell73721_edge08_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 264 8 = true := by
  decide +kernel
private theorem cell73721_edge08_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 272 8 = true := by
  decide +kernel
private theorem cell73721_edge08_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 280 8 = true := by
  decide +kernel

theorem cell73721_edge08 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 256 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=256) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=256) (a:=8) (b:=8) cell73721_edge08_0 cell73721_edge08_1)
    (checkRange_join (t:=test) (l:=272) (a:=8) (b:=8) cell73721_edge08_2 cell73721_edge08_3)
#print axioms cell73721_edge08
end Favard.BalancedEndpointInverse
