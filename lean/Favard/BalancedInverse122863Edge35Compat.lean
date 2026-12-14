import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge35_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1120 8 = true := by
  decide +kernel
private theorem cell122863_edge35_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1128 8 = true := by
  decide +kernel
private theorem cell122863_edge35_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1136 8 = true := by
  decide +kernel
private theorem cell122863_edge35_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1144 8 = true := by
  decide +kernel

theorem cell122863_edge35 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1120 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1120) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1120) (a:=8) (b:=8) cell122863_edge35_0 cell122863_edge35_1)
    (checkRange_join (t:=test) (l:=1136) (a:=8) (b:=8) cell122863_edge35_2 cell122863_edge35_3)
#print axioms cell122863_edge35
end Favard.BalancedEndpointInverse
