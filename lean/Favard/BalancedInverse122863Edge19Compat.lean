import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge19_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 608 8 = true := by
  decide +kernel
private theorem cell122863_edge19_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 616 8 = true := by
  decide +kernel
private theorem cell122863_edge19_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 624 8 = true := by
  decide +kernel
private theorem cell122863_edge19_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 632 8 = true := by
  decide +kernel

theorem cell122863_edge19 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 608 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=608) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=608) (a:=8) (b:=8) cell122863_edge19_0 cell122863_edge19_1)
    (checkRange_join (t:=test) (l:=624) (a:=8) (b:=8) cell122863_edge19_2 cell122863_edge19_3)
#print axioms cell122863_edge19
end Favard.BalancedEndpointInverse
