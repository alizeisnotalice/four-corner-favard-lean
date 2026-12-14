import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window160256 : fastPackedCompare row word 160256 512 false = true ∧ fastPackedPositive row word 160256 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window160768 : fastPackedCompare row word 160768 512 false = true ∧ fastPackedPositive row word 160768 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window161280 : fastPackedCompare row word 161280 512 false = true ∧ fastPackedPositive row word 161280 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window161792 : fastPackedCompare row word 161792 512 false = true ∧ fastPackedPositive row word 161792 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
