import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window90128 : fastPackedCompare row word 90128 512 false = true ∧ fastPackedPositive row word 90128 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90640 : fastPackedCompare row word 90640 512 false = true ∧ fastPackedPositive row word 90640 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91152 : fastPackedCompare row word 91152 512 false = true ∧ fastPackedPositive row word 91152 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91664 : fastPackedCompare row word 91664 512 false = true ∧ fastPackedPositive row word 91664 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
