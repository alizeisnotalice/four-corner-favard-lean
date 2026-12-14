import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window31750 : fastPackedCompare row word 31750 512 false = true ∧ fastPackedPositive row word 31750 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32262 : fastPackedCompare row word 32262 503 false = true ∧ fastPackedPositive row word 32262 503 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32765 : fastPackedCompare row word 32765 1 false = true ∧ fastPackedPositive row word 32765 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32766 : fastPackedCompare row word 32766 4 false = true ∧ fastPackedPositive row word 32766 4 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
