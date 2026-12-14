import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge38_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1216 8 = true := by
  decide +kernel
private theorem cell122863_edge38_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1224 8 = true := by
  decide +kernel
private theorem cell122863_edge38_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1232 8 = true := by
  decide +kernel
private theorem cell122863_edge38_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1240 8 = true := by
  decide +kernel

theorem cell122863_edge38 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1216 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1216) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1216) (a:=8) (b:=8) cell122863_edge38_0 cell122863_edge38_1)
    (checkRange_join (t:=test) (l:=1232) (a:=8) (b:=8) cell122863_edge38_2 cell122863_edge38_3)
#print axioms cell122863_edge38
end Favard.BalancedEndpointInverse
