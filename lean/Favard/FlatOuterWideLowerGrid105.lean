import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window175118 : fastPackedCompare row word 175118 512 false = true ∧ fastPackedPositive row word 175118 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175630 : fastPackedCompare row word 175630 512 false = true ∧ fastPackedPositive row word 175630 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176142 : fastPackedCompare row word 176142 512 false = true ∧ fastPackedPositive row word 176142 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176654 : fastPackedCompare row word 176654 512 false = true ∧ fastPackedPositive row word 176654 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
