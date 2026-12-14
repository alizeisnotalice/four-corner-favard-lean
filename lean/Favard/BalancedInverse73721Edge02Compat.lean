import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge02_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 64 8 = true := by
  decide +kernel
private theorem cell73721_edge02_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 72 8 = true := by
  decide +kernel
private theorem cell73721_edge02_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 80 8 = true := by
  decide +kernel
private theorem cell73721_edge02_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 88 8 = true := by
  decide +kernel

theorem cell73721_edge02 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 64 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=64) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=64) (a:=8) (b:=8) cell73721_edge02_0 cell73721_edge02_1)
    (checkRange_join (t:=test) (l:=80) (a:=8) (b:=8) cell73721_edge02_2 cell73721_edge02_3)
#print axioms cell73721_edge02
end Favard.BalancedEndpointInverse
