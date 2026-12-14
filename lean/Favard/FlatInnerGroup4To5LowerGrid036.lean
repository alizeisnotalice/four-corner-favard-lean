import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window69123 : fastPackedCompare row word 69123 512 false = true ∧ fastPackedPositive row word 69123 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window69635 : fastPackedCompare row word 69635 512 false = true ∧ fastPackedPositive row word 69635 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70147 : fastPackedCompare row word 70147 512 false = true ∧ fastPackedPositive row word 70147 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70659 : fastPackedCompare row word 70659 512 false = true ∧ fastPackedPositive row word 70659 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
