import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge33_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1056 8 = true := by
  decide +kernel
private theorem cell122863_edge33_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1064 8 = true := by
  decide +kernel
private theorem cell122863_edge33_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1072 8 = true := by
  decide +kernel
private theorem cell122863_edge33_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1080 8 = true := by
  decide +kernel

theorem cell122863_edge33 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 1056 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1056) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1056) (a:=8) (b:=8) cell122863_edge33_0 cell122863_edge33_1)
    (checkRange_join (t:=test) (l:=1072) (a:=8) (b:=8) cell122863_edge33_2 cell122863_edge33_3)
#print axioms cell122863_edge33
end Favard.BalancedEndpointInverse
