import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window117253 : fastPackedCompare row word 117253 512 false = true ∧ fastPackedPositive row word 117253 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117765 : fastPackedCompare row word 117765 512 false = true ∧ fastPackedPositive row word 117765 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118277 : fastPackedCompare row word 118277 512 false = true ∧ fastPackedPositive row word 118277 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118789 : fastPackedCompare row word 118789 512 false = true ∧ fastPackedPositive row word 118789 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
