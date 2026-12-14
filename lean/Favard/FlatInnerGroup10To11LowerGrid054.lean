import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window104451 : fastPackedCompare row word 104451 512 false = true ∧ fastPackedPositive row word 104451 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104963 : fastPackedCompare row word 104963 512 false = true ∧ fastPackedPositive row word 104963 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105475 : fastPackedCompare row word 105475 512 false = true ∧ fastPackedPositive row word 105475 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105987 : fastPackedCompare row word 105987 512 false = true ∧ fastPackedPositive row word 105987 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
