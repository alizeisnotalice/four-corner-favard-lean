import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge15_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 480 8 = true := by
  decide +kernel
private theorem cell122863_edge15_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 488 8 = true := by
  decide +kernel
private theorem cell122863_edge15_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 496 8 = true := by
  decide +kernel
private theorem cell122863_edge15_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 504 8 = true := by
  decide +kernel

theorem cell122863_edge15 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 480 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=480) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=480) (a:=8) (b:=8) cell122863_edge15_0 cell122863_edge15_1)
    (checkRange_join (t:=test) (l:=496) (a:=8) (b:=8) cell122863_edge15_2 cell122863_edge15_3)
#print axioms cell122863_edge15
end Favard.BalancedEndpointInverse
