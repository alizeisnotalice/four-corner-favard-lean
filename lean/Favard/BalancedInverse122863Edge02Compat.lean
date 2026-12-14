import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem cell122863_edge02 :
    checkRange (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 64 32 = true := by
  decide +kernel
#print axioms cell122863_edge02
end Favard.BalancedEndpointInverse
