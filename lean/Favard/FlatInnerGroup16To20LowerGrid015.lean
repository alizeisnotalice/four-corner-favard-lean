import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window29194 : fastPackedCompare row word 29194 512 false = true ∧ fastPackedPositive row word 29194 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29706 : fastPackedCompare row word 29706 512 false = true ∧ fastPackedPositive row word 29706 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30218 : fastPackedCompare row word 30218 512 false = true ∧ fastPackedPositive row word 30218 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30730 : fastPackedCompare row word 30730 512 false = true ∧ fastPackedPositive row word 30730 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
