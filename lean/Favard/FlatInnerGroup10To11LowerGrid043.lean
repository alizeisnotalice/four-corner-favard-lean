import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window83462 : fastPackedCompare row word 83462 512 false = true ∧ fastPackedPositive row word 83462 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83974 : fastPackedCompare row word 83974 512 false = true ∧ fastPackedPositive row word 83974 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84486 : fastPackedCompare row word 84486 512 false = true ∧ fastPackedPositive row word 84486 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84998 : fastPackedCompare row word 84998 512 false = true ∧ fastPackedPositive row word 84998 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
