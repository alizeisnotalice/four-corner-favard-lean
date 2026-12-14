import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window98821 : fastPackedCompare row word 98821 512 false = true ∧ fastPackedPositive row word 98821 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99333 : fastPackedCompare row word 99333 512 false = true ∧ fastPackedPositive row word 99333 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99845 : fastPackedCompare row word 99845 512 false = true ∧ fastPackedPositive row word 99845 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100357 : fastPackedCompare row word 100357 512 false = true ∧ fastPackedPositive row word 100357 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
