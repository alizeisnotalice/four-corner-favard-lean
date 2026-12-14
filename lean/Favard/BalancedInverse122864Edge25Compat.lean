import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge25_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 800 8 = true := by
  decide +kernel
private theorem cell122864_edge25_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 808 8 = true := by
  decide +kernel
private theorem cell122864_edge25_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 816 8 = true := by
  decide +kernel
private theorem cell122864_edge25_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 824 8 = true := by
  decide +kernel

theorem cell122864_edge25 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 800 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=800) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=800) (a:=8) (b:=8) cell122864_edge25_0 cell122864_edge25_1)
    (checkRange_join (t:=test) (l:=816) (a:=8) (b:=8) cell122864_edge25_2 cell122864_edge25_3)
#print axioms cell122864_edge25
end Favard.BalancedEndpointInverse
