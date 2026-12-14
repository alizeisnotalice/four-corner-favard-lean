import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122863_edge26_0 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 832 8 = true := by
  decide +kernel
private theorem cell122863_edge26_1 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 840 8 = true := by
  decide +kernel
private theorem cell122863_edge26_2 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 848 8 = true := by
  decide +kernel
private theorem cell122863_edge26_3 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 856 8 = true := by
  decide +kernel

theorem cell122863_edge26 : checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 832 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=832) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=832) (a:=8) (b:=8) cell122863_edge26_0 cell122863_edge26_1)
    (checkRange_join (t:=test) (l:=848) (a:=8) (b:=8) cell122863_edge26_2 cell122863_edge26_3)
#print axioms cell122863_edge26
end Favard.BalancedEndpointInverse
