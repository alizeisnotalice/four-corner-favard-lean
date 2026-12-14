import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window19461 : fastPackedCompare row word 19461 512 false = true ∧ fastPackedPositive row word 19461 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19973 : fastPackedCompare row word 19973 512 false = true ∧ fastPackedPositive row word 19973 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20485 : fastPackedCompare row word 20485 512 false = true ∧ fastPackedPositive row word 20485 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20997 : fastPackedCompare row word 20997 512 false = true ∧ fastPackedPositive row word 20997 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
