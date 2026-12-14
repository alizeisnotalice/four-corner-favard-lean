import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge27_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 864 8 = true := by
  decide +kernel
private theorem cell122863_edge27_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 872 8 = true := by
  decide +kernel
private theorem cell122863_edge27_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 880 8 = true := by
  decide +kernel
private theorem cell122863_edge27_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 888 8 = true := by
  decide +kernel

theorem cell122863_edge27 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 864 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=864) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=864) (a:=8) (b:=8) cell122863_edge27_0 cell122863_edge27_1)
    (checkRange_join (t:=test) (l:=880) (a:=8) (b:=8) cell122863_edge27_2 cell122863_edge27_3)
#print axioms cell122863_edge27
end Favard.BalancedEndpointInverse
