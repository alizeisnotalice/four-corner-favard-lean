import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge01_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 32 8 = true := by
  decide +kernel
private theorem cell122864_edge01_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 40 8 = true := by
  decide +kernel
private theorem cell122864_edge01_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 48 8 = true := by
  decide +kernel
private theorem cell122864_edge01_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 56 8 = true := by
  decide +kernel

theorem cell122864_edge01 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 32 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=32) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=32) (a:=8) (b:=8) cell122864_edge01_0 cell122864_edge01_1)
    (checkRange_join (t:=test) (l:=48) (a:=8) (b:=8) cell122864_edge01_2 cell122864_edge01_3)
#print axioms cell122864_edge01
end Favard.BalancedEndpointInverse
