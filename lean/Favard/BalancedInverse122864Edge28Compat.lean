import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge28_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 896 8 = true := by
  decide +kernel
private theorem cell122864_edge28_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 904 8 = true := by
  decide +kernel
private theorem cell122864_edge28_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 912 8 = true := by
  decide +kernel
private theorem cell122864_edge28_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 920 8 = true := by
  decide +kernel

theorem cell122864_edge28 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 896 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=896) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=896) (a:=8) (b:=8) cell122864_edge28_0 cell122864_edge28_1)
    (checkRange_join (t:=test) (l:=912) (a:=8) (b:=8) cell122864_edge28_2 cell122864_edge28_3)
#print axioms cell122864_edge28
end Favard.BalancedEndpointInverse
