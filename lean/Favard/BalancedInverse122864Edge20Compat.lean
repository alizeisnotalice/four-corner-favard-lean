import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge20_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 640 8 = true := by
  decide +kernel
private theorem cell122864_edge20_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 648 8 = true := by
  decide +kernel
private theorem cell122864_edge20_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 656 8 = true := by
  decide +kernel
private theorem cell122864_edge20_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 664 8 = true := by
  decide +kernel

theorem cell122864_edge20 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 640 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=640) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=640) (a:=8) (b:=8) cell122864_edge20_0 cell122864_edge20_1)
    (checkRange_join (t:=test) (l:=656) (a:=8) (b:=8) cell122864_edge20_2 cell122864_edge20_3)
#print axioms cell122864_edge20
end Favard.BalancedEndpointInverse
