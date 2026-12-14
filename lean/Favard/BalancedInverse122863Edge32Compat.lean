import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge32_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1024 8 = true := by
  decide +kernel
private theorem cell122863_edge32_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1032 8 = true := by
  decide +kernel
private theorem cell122863_edge32_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1040 8 = true := by
  decide +kernel
private theorem cell122863_edge32_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1048 8 = true := by
  decide +kernel

theorem cell122863_edge32 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1024 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1024) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1024) (a:=8) (b:=8) cell122863_edge32_0 cell122863_edge32_1)
    (checkRange_join (t:=test) (l:=1040) (a:=8) (b:=8) cell122863_edge32_2 cell122863_edge32_3)
#print axioms cell122863_edge32
end Favard.BalancedEndpointInverse
