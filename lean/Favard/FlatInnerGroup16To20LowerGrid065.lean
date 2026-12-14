import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window125445 : fastPackedCompare row word 125445 512 false = true ∧ fastPackedPositive row word 125445 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125957 : fastPackedCompare row word 125957 512 false = true ∧ fastPackedPositive row word 125957 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126469 : fastPackedCompare row word 126469 512 false = true ∧ fastPackedPositive row word 126469 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126981 : fastPackedCompare row word 126981 512 false = true ∧ fastPackedPositive row word 126981 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
