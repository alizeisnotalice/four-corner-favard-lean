import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge29_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 928 8 = true := by
  decide +kernel
private theorem cell122864_edge29_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 936 8 = true := by
  decide +kernel
private theorem cell122864_edge29_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 944 8 = true := by
  decide +kernel
private theorem cell122864_edge29_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 952 8 = true := by
  decide +kernel

theorem cell122864_edge29 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 928 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=928) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=928) (a:=8) (b:=8) cell122864_edge29_0 cell122864_edge29_1)
    (checkRange_join (t:=test) (l:=944) (a:=8) (b:=8) cell122864_edge29_2 cell122864_edge29_3)
#print axioms cell122864_edge29
end Favard.BalancedEndpointInverse
