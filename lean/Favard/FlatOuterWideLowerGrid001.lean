import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window19 : fastPackedCompare row word 19 1 false = true ∧ fastPackedPositive row word 19 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20 : fastPackedCompare row word 20 1 false = true ∧ fastPackedPositive row word 20 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21 : fastPackedCompare row word 21 1 false = true ∧ fastPackedPositive row word 21 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22 : fastPackedCompare row word 22 1 false = true ∧ fastPackedPositive row word 22 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
