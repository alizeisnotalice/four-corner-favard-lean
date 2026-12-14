import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window181253 : fastPackedCompare row word 181253 512 false = true ∧ fastPackedPositive row word 181253 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181765 : fastPackedCompare row word 181765 512 false = true ∧ fastPackedPositive row word 181765 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182277 : fastPackedCompare row word 182277 512 false = true ∧ fastPackedPositive row word 182277 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182789 : fastPackedCompare row word 182789 512 false = true ∧ fastPackedPositive row word 182789 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
