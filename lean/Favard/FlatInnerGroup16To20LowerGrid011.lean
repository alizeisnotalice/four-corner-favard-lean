import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window21002 : fastPackedCompare row word 21002 512 false = true ∧ fastPackedPositive row word 21002 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21514 : fastPackedCompare row word 21514 512 false = true ∧ fastPackedPositive row word 21514 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22026 : fastPackedCompare row word 22026 512 false = true ∧ fastPackedPositive row word 22026 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22538 : fastPackedCompare row word 22538 512 false = true ∧ fastPackedPositive row word 22538 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
