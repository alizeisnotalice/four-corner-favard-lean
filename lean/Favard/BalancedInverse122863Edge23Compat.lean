import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge23_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 736 8 = true := by
  decide +kernel
private theorem cell122863_edge23_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 744 8 = true := by
  decide +kernel
private theorem cell122863_edge23_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 752 8 = true := by
  decide +kernel
private theorem cell122863_edge23_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 760 8 = true := by
  decide +kernel

theorem cell122863_edge23 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 736 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=736) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=736) (a:=8) (b:=8) cell122863_edge23_0 cell122863_edge23_1)
    (checkRange_join (t:=test) (l:=752) (a:=8) (b:=8) cell122863_edge23_2 cell122863_edge23_3)
#print axioms cell122863_edge23
end Favard.BalancedEndpointInverse
