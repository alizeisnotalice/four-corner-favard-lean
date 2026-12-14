import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window171016 : fastPackedCompare row word 171016 512 false = true ∧ fastPackedPositive row word 171016 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171528 : fastPackedCompare row word 171528 512 false = true ∧ fastPackedPositive row word 171528 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172040 : fastPackedCompare row word 172040 512 false = true ∧ fastPackedPositive row word 172040 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172552 : fastPackedCompare row word 172552 512 false = true ∧ fastPackedPositive row word 172552 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
