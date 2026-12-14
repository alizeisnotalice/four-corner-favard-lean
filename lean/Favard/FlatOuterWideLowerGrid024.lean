import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window35854 : fastPackedCompare row word 35854 512 false = true ∧ fastPackedPositive row word 35854 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36366 : fastPackedCompare row word 36366 512 false = true ∧ fastPackedPositive row word 36366 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36878 : fastPackedCompare row word 36878 512 false = true ∧ fastPackedPositive row word 36878 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37390 : fastPackedCompare row word 37390 512 false = true ∧ fastPackedPositive row word 37390 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
