import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window85507 : fastPackedCompare row word 85507 512 false = true ∧ fastPackedPositive row word 85507 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86019 : fastPackedCompare row word 86019 512 false = true ∧ fastPackedPositive row word 86019 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86531 : fastPackedCompare row word 86531 512 false = true ∧ fastPackedPositive row word 86531 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87043 : fastPackedCompare row word 87043 512 false = true ∧ fastPackedPositive row word 87043 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
