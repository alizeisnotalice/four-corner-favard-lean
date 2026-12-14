import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge11_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 352 8 = true := by
  decide +kernel
private theorem cell122863_edge11_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 360 8 = true := by
  decide +kernel
private theorem cell122863_edge11_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 368 8 = true := by
  decide +kernel
private theorem cell122863_edge11_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 376 8 = true := by
  decide +kernel

theorem cell122863_edge11 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 352 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=352) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=352) (a:=8) (b:=8) cell122863_edge11_0 cell122863_edge11_1)
    (checkRange_join (t:=test) (l:=368) (a:=8) (b:=8) cell122863_edge11_2 cell122863_edge11_3)
#print axioms cell122863_edge11
end Favard.BalancedEndpointInverse
