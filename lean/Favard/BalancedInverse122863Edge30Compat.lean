import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge30_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 960 8 = true := by
  decide +kernel
private theorem cell122863_edge30_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 968 8 = true := by
  decide +kernel
private theorem cell122863_edge30_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 976 8 = true := by
  decide +kernel
private theorem cell122863_edge30_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 984 8 = true := by
  decide +kernel

theorem cell122863_edge30 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 960 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=960) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=960) (a:=8) (b:=8) cell122863_edge30_0 cell122863_edge30_1)
    (checkRange_join (t:=test) (l:=976) (a:=8) (b:=8) cell122863_edge30_2 cell122863_edge30_3)
#print axioms cell122863_edge30
end Favard.BalancedEndpointInverse
