import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window191493 : fastPackedCompare row word 191493 512 false = true ∧ fastPackedPositive row word 191493 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192005 : fastPackedCompare row word 192005 512 false = true ∧ fastPackedPositive row word 192005 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192517 : fastPackedCompare row word 192517 512 false = true ∧ fastPackedPositive row word 192517 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window193029 : fastPackedCompare row word 193029 512 false = true ∧ fastPackedPositive row word 193029 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
