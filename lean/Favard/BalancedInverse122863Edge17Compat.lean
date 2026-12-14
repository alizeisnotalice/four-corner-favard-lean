import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge17_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 544 8 = true := by
  decide +kernel
private theorem cell122863_edge17_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 552 8 = true := by
  decide +kernel
private theorem cell122863_edge17_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 560 8 = true := by
  decide +kernel
private theorem cell122863_edge17_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 568 8 = true := by
  decide +kernel

theorem cell122863_edge17 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 544 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=544) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=544) (a:=8) (b:=8) cell122863_edge17_0 cell122863_edge17_1)
    (checkRange_join (t:=test) (l:=560) (a:=8) (b:=8) cell122863_edge17_2 cell122863_edge17_3)
#print axioms cell122863_edge17
end Favard.BalancedEndpointInverse
