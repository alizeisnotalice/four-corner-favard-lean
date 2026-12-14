import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window65027 : fastPackedCompare row word 65027 503 false = true ∧ fastPackedPositive row word 65027 503 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65530 : fastPackedCompare row word 65530 1 false = true ∧ fastPackedPositive row word 65530 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65531 : fastPackedCompare row word 65531 5 false = true ∧ fastPackedPositive row word 65531 5 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 5 false = true ∧ fastPackedPositive row word 65536 5 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
