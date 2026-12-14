import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window30236 : fastPackedCompare row word 30236 512 false = true ∧ fastPackedPositive row word 30236 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30748 : fastPackedCompare row word 30748 512 false = true ∧ fastPackedPositive row word 30748 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31260 : fastPackedCompare row word 31260 512 false = true ∧ fastPackedPositive row word 31260 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31772 : fastPackedCompare row word 31772 512 false = true ∧ fastPackedPositive row word 31772 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
