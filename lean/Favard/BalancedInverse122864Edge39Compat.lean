import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInverseRangeSplit

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem cell122864_edge39_0 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1248 8 = true := by
  decide +kernel
private theorem cell122864_edge39_1 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1256 8 = true := by
  decide +kernel
private theorem cell122864_edge39_2 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1264 8 = true := by
  decide +kernel
private theorem cell122864_edge39_3 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1272 8 = true := by
  decide +kernel

theorem cell122864_edge39 : checkRange (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 1248 32 = true :=
  let test : ℕ → Bool := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))
  checkRange_join (t:=test) (l:=1248) (a:=16) (b:=16)
    (checkRange_join (t:=test) (l:=1248) (a:=8) (b:=8) cell122864_edge39_0 cell122864_edge39_1)
    (checkRange_join (t:=test) (l:=1264) (a:=8) (b:=8) cell122864_edge39_2 cell122864_edge39_3)
#print axioms cell122864_edge39
end Favard.BalancedEndpointInverse
