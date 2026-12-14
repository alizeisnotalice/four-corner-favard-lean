import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window227840 : fastPackedCompare row word 227840 512 false = true ∧ fastPackedPositive row word 227840 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window228352 : fastPackedCompare row word 228352 512 false = true ∧ fastPackedPositive row word 228352 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window228864 : fastPackedCompare row word 228864 512 false = true ∧ fastPackedPositive row word 228864 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window229376 : fastPackedCompare row word 229376 512 false = true ∧ fastPackedPositive row word 229376 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
