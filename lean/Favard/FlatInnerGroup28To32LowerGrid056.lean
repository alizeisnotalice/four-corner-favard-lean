import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window107016 : fastPackedCompare row word 107016 512 false = true ∧ fastPackedPositive row word 107016 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107528 : fastPackedCompare row word 107528 512 false = true ∧ fastPackedPositive row word 107528 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108040 : fastPackedCompare row word 108040 512 false = true ∧ fastPackedPositive row word 108040 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108552 : fastPackedCompare row word 108552 512 false = true ∧ fastPackedPositive row word 108552 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
