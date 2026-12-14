import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge21_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 672 8 = true := by
  decide +kernel
private theorem cell122864_edge21_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 680 8 = true := by
  decide +kernel
private theorem cell122864_edge21_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 688 8 = true := by
  decide +kernel
private theorem cell122864_edge21_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 696 8 = true := by
  decide +kernel

theorem cell122864_edge21 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 672 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=672) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=672) (a:=8) (b:=8) cell122864_edge21_0 cell122864_edge21_1)
    (checkRange_join (t:=test) (l:=688) (a:=8) (b:=8) cell122864_edge21_2 cell122864_edge21_3)
#print axioms cell122864_edge21
end Favard.BalancedEndpointInverse
