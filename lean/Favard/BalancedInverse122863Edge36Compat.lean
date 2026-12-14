import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge36_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1152 8 = true := by
  decide +kernel
private theorem cell122863_edge36_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1160 8 = true := by
  decide +kernel
private theorem cell122863_edge36_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1168 8 = true := by
  decide +kernel
private theorem cell122863_edge36_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1176 8 = true := by
  decide +kernel

theorem cell122863_edge36 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1152 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1152) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1152) (a:=8) (b:=8) cell122863_edge36_0 cell122863_edge36_1)
    (checkRange_join (t:=test) (l:=1168) (a:=8) (b:=8) cell122863_edge36_2 cell122863_edge36_3)
#print axioms cell122863_edge36
end Favard.BalancedEndpointInverse
