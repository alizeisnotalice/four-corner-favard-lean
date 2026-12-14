import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window195591 : fastPackedCompare row word 195591 512 false = true ∧ fastPackedPositive row word 195591 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196103 : fastPackedCompare row word 196103 505 false = true ∧ fastPackedPositive row word 196103 505 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 false = true ∧ fastPackedPositive row word 196608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window197120 : fastPackedCompare row word 197120 512 false = true ∧ fastPackedPositive row word 197120 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
