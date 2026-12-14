import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge14_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 448 8 = true := by
  decide +kernel
private theorem cell122864_edge14_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 456 8 = true := by
  decide +kernel
private theorem cell122864_edge14_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 464 8 = true := by
  decide +kernel
private theorem cell122864_edge14_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 472 8 = true := by
  decide +kernel

theorem cell122864_edge14 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 448 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=448) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=448) (a:=8) (b:=8) cell122864_edge14_0 cell122864_edge14_1)
    (checkRange_join (t:=test) (l:=464) (a:=8) (b:=8) cell122864_edge14_2 cell122864_edge14_3)
#print axioms cell122864_edge14
end Favard.BalancedEndpointInverse
