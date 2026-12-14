import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window113160 : fastPackedCompare row word 113160 512 false = true ∧ fastPackedPositive row word 113160 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113672 : fastPackedCompare row word 113672 512 false = true ∧ fastPackedPositive row word 113672 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114184 : fastPackedCompare row word 114184 512 false = true ∧ fastPackedPositive row word 114184 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114696 : fastPackedCompare row word 114696 512 false = true ∧ fastPackedPositive row word 114696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
