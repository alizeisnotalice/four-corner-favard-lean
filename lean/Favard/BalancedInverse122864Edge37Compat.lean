import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge37_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1184 8 = true := by
  decide +kernel
private theorem cell122864_edge37_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1192 8 = true := by
  decide +kernel
private theorem cell122864_edge37_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1200 8 = true := by
  decide +kernel
private theorem cell122864_edge37_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1208 8 = true := by
  decide +kernel

theorem cell122864_edge37 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1184 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1184) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1184) (a:=8) (b:=8) cell122864_edge37_0 cell122864_edge37_1)
    (checkRange_join (t:=test) (l:=1200) (a:=8) (b:=8) cell122864_edge37_2 cell122864_edge37_3)
#print axioms cell122864_edge37
end Favard.BalancedEndpointInverse
