import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window39941 : fastPackedCompare row word 39941 512 false = true ∧ fastPackedPositive row word 39941 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40453 : fastPackedCompare row word 40453 512 false = true ∧ fastPackedPositive row word 40453 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40965 : fastPackedCompare row word 40965 512 false = true ∧ fastPackedPositive row word 40965 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window41477 : fastPackedCompare row word 41477 512 false = true ∧ fastPackedPositive row word 41477 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
