import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window173061 : fastPackedCompare row word 173061 512 false = true ∧ fastPackedPositive row word 173061 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173573 : fastPackedCompare row word 173573 512 false = true ∧ fastPackedPositive row word 173573 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174085 : fastPackedCompare row word 174085 512 false = true ∧ fastPackedPositive row word 174085 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174597 : fastPackedCompare row word 174597 512 false = true ∧ fastPackedPositive row word 174597 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
