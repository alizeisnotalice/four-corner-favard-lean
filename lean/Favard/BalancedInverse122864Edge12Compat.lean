import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge12_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 384 8 = true := by
  decide +kernel
private theorem cell122864_edge12_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 392 8 = true := by
  decide +kernel
private theorem cell122864_edge12_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 400 8 = true := by
  decide +kernel
private theorem cell122864_edge12_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 408 8 = true := by
  decide +kernel

theorem cell122864_edge12 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 384 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=384) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=384) (a:=8) (b:=8) cell122864_edge12_0 cell122864_edge12_1)
    (checkRange_join (t:=test) (l:=400) (a:=8) (b:=8) cell122864_edge12_2 cell122864_edge12_3)
#print axioms cell122864_edge12
end Favard.BalancedEndpointInverse
