import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window173063 : fastPackedCompare row word 173063 512 false = true ∧ fastPackedPositive row word 173063 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173575 : fastPackedCompare row word 173575 512 false = true ∧ fastPackedPositive row word 173575 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174087 : fastPackedCompare row word 174087 512 false = true ∧ fastPackedPositive row word 174087 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174599 : fastPackedCompare row word 174599 512 false = true ∧ fastPackedPositive row word 174599 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
