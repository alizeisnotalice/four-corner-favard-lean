import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge05_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 160 8 = true := by
  decide +kernel
private theorem cell73721_edge05_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 168 8 = true := by
  decide +kernel
private theorem cell73721_edge05_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 176 8 = true := by
  decide +kernel
private theorem cell73721_edge05_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 184 8 = true := by
  decide +kernel

theorem cell73721_edge05 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 160 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=160) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=160) (a:=8) (b:=8) cell73721_edge05_0 cell73721_edge05_1)
    (checkRange_join (t:=test) (l:=176) (a:=8) (b:=8) cell73721_edge05_2 cell73721_edge05_3)
#print axioms cell73721_edge05
end Favard.BalancedEndpointInverse
