import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window35848 : fastPackedCompare row word 35848 512 false = true ∧ fastPackedPositive row word 35848 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36360 : fastPackedCompare row word 36360 512 false = true ∧ fastPackedPositive row word 36360 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36872 : fastPackedCompare row word 36872 512 false = true ∧ fastPackedPositive row word 36872 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37384 : fastPackedCompare row word 37384 512 false = true ∧ fastPackedPositive row word 37384 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
