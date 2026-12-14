import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window10768 : fastPackedCompare row word 10768 512 false = true ∧ fastPackedPositive row word 10768 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11280 : fastPackedCompare row word 11280 512 false = true ∧ fastPackedPositive row word 11280 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11792 : fastPackedCompare row word 11792 512 false = true ∧ fastPackedPositive row word 11792 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12304 : fastPackedCompare row word 12304 512 false = true ∧ fastPackedPositive row word 12304 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
