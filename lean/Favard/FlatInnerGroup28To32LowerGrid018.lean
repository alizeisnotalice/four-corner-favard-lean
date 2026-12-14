import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window33800 : fastPackedCompare row word 33800 512 false = true ∧ fastPackedPositive row word 33800 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34312 : fastPackedCompare row word 34312 512 false = true ∧ fastPackedPositive row word 34312 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34824 : fastPackedCompare row word 34824 512 false = true ∧ fastPackedPositive row word 34824 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window35336 : fastPackedCompare row word 35336 512 false = true ∧ fastPackedPositive row word 35336 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
