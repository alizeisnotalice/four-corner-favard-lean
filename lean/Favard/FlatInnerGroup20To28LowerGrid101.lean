import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window191495 : fastPackedCompare row word 191495 512 false = true ∧ fastPackedPositive row word 191495 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192007 : fastPackedCompare row word 192007 512 false = true ∧ fastPackedPositive row word 192007 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192519 : fastPackedCompare row word 192519 512 false = true ∧ fastPackedPositive row word 192519 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window193031 : fastPackedCompare row word 193031 512 false = true ∧ fastPackedPositive row word 193031 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
