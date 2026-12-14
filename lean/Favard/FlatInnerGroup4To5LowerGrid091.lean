import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window178690 : fastPackedCompare row word 178690 512 false = true ∧ fastPackedPositive row word 178690 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179202 : fastPackedCompare row word 179202 512 false = true ∧ fastPackedPositive row word 179202 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179714 : fastPackedCompare row word 179714 512 false = true ∧ fastPackedPositive row word 179714 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180226 : fastPackedCompare row word 180226 512 false = true ∧ fastPackedPositive row word 180226 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
