import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window141312 : fastPackedCompare row word 141312 512 false = true ∧ fastPackedPositive row word 141312 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window141824 : fastPackedCompare row word 141824 512 false = true ∧ fastPackedPositive row word 141824 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window142336 : fastPackedCompare row word 142336 512 false = true ∧ fastPackedPositive row word 142336 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window142848 : fastPackedCompare row word 142848 512 false = true ∧ fastPackedPositive row word 142848 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
