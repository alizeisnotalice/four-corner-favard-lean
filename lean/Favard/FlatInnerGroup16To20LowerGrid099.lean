import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window193541 : fastPackedCompare row word 193541 512 false = true ∧ fastPackedPositive row word 193541 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194053 : fastPackedCompare row word 194053 512 false = true ∧ fastPackedPositive row word 194053 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194565 : fastPackedCompare row word 194565 512 false = true ∧ fastPackedPositive row word 194565 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195077 : fastPackedCompare row word 195077 512 false = true ∧ fastPackedPositive row word 195077 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
