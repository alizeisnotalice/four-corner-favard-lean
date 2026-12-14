import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge04_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 128 8 = true := by
  decide +kernel
private theorem cell73721_edge04_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 136 8 = true := by
  decide +kernel
private theorem cell73721_edge04_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 144 8 = true := by
  decide +kernel
private theorem cell73721_edge04_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 152 8 = true := by
  decide +kernel

theorem cell73721_edge04 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 128 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=128) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=128) (a:=8) (b:=8) cell73721_edge04_0 cell73721_edge04_1)
    (checkRange_join (t:=test) (l:=144) (a:=8) (b:=8) cell73721_edge04_2 cell73721_edge04_3)
#print axioms cell73721_edge04
end Favard.BalancedEndpointInverse
