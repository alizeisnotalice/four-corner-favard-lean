import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window120334 : fastPackedCompare row word 120334 512 false = true ∧ fastPackedPositive row word 120334 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120846 : fastPackedCompare row word 120846 512 false = true ∧ fastPackedPositive row word 120846 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121358 : fastPackedCompare row word 121358 512 false = true ∧ fastPackedPositive row word 121358 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121870 : fastPackedCompare row word 121870 512 false = true ∧ fastPackedPositive row word 121870 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
