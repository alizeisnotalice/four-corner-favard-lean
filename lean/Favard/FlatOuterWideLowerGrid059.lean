import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window94236 : fastPackedCompare row word 94236 512 false = true ∧ fastPackedPositive row word 94236 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94748 : fastPackedCompare row word 94748 512 false = true ∧ fastPackedPositive row word 94748 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95260 : fastPackedCompare row word 95260 512 false = true ∧ fastPackedPositive row word 95260 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95772 : fastPackedCompare row word 95772 512 false = true ∧ fastPackedPositive row word 95772 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
