import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window102920 : fastPackedCompare row word 102920 512 false = true ∧ fastPackedPositive row word 102920 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103432 : fastPackedCompare row word 103432 512 false = true ∧ fastPackedPositive row word 103432 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103944 : fastPackedCompare row word 103944 512 false = true ∧ fastPackedPositive row word 103944 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104456 : fastPackedCompare row word 104456 512 false = true ∧ fastPackedPositive row word 104456 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
