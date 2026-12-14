import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge13_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 416 8 = true := by
  decide +kernel
private theorem cell122864_edge13_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 424 8 = true := by
  decide +kernel
private theorem cell122864_edge13_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 432 8 = true := by
  decide +kernel
private theorem cell122864_edge13_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 440 8 = true := by
  decide +kernel

theorem cell122864_edge13 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 416 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=416) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=416) (a:=8) (b:=8) cell122864_edge13_0 cell122864_edge13_1)
    (checkRange_join (t:=test) (l:=432) (a:=8) (b:=8) cell122864_edge13_2 cell122864_edge13_3)
#print axioms cell122864_edge13
end Favard.BalancedEndpointInverse
