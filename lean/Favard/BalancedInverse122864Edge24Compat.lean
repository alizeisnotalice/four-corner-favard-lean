import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge24_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 768 8 = true := by
  decide +kernel
private theorem cell122864_edge24_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 776 8 = true := by
  decide +kernel
private theorem cell122864_edge24_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 784 8 = true := by
  decide +kernel
private theorem cell122864_edge24_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 792 8 = true := by
  decide +kernel

theorem cell122864_edge24 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 768 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=768) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=768) (a:=8) (b:=8) cell122864_edge24_0 cell122864_edge24_1)
    (checkRange_join (t:=test) (l:=784) (a:=8) (b:=8) cell122864_edge24_2 cell122864_edge24_3)
#print axioms cell122864_edge24
end Favard.BalancedEndpointInverse
