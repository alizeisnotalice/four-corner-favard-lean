import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge31_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 992 8 = true := by
  decide +kernel
private theorem cell122864_edge31_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1000 8 = true := by
  decide +kernel
private theorem cell122864_edge31_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1008 8 = true := by
  decide +kernel
private theorem cell122864_edge31_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1016 8 = true := by
  decide +kernel

theorem cell122864_edge31 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 992 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=992) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=992) (a:=8) (b:=8) cell122864_edge31_0 cell122864_edge31_1)
    (checkRange_join (t:=test) (l:=1008) (a:=8) (b:=8) cell122864_edge31_2 cell122864_edge31_3)
#print axioms cell122864_edge31
end Favard.BalancedEndpointInverse
