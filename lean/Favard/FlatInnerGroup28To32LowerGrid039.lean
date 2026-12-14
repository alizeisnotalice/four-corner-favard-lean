import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window73744 : fastPackedCompare row word 73744 512 false = true ∧ fastPackedPositive row word 73744 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74256 : fastPackedCompare row word 74256 512 false = true ∧ fastPackedPositive row word 74256 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74768 : fastPackedCompare row word 74768 512 false = true ∧ fastPackedPositive row word 74768 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75280 : fastPackedCompare row word 75280 512 false = true ∧ fastPackedPositive row word 75280 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
