import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell73721_edge03_0 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 96 8 = true := by
  decide +kernel
private theorem cell73721_edge03_1 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 104 8 = true := by
  decide +kernel
private theorem cell73721_edge03_2 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 112 8 = true := by
  decide +kernel
private theorem cell73721_edge03_3 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 120 8 = true := by
  decide +kernel

theorem cell73721_edge03 : checkRange (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 96 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=96) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=96) (a:=8) (b:=8) cell73721_edge03_0 cell73721_edge03_1)
    (checkRange_join (t:=test) (l:=112) (a:=8) (b:=8) cell73721_edge03_2 cell73721_edge03_3)
#print axioms cell73721_edge03
end Favard.BalancedEndpointInverse
