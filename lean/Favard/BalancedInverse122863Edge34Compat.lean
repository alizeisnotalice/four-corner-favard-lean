import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge34_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1088 8 = true := by
  decide +kernel
private theorem cell122863_edge34_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1096 8 = true := by
  decide +kernel
private theorem cell122863_edge34_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1104 8 = true := by
  decide +kernel
private theorem cell122863_edge34_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1112 8 = true := by
  decide +kernel

theorem cell122863_edge34 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1088 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1088) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1088) (a:=8) (b:=8) cell122863_edge34_0 cell122863_edge34_1)
    (checkRange_join (t:=test) (l:=1104) (a:=8) (b:=8) cell122863_edge34_2 cell122863_edge34_3)
#print axioms cell122863_edge34
end Favard.BalancedEndpointInverse
