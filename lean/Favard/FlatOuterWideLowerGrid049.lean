import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window73756 : fastPackedCompare row word 73756 512 false = true ∧ fastPackedPositive row word 73756 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74268 : fastPackedCompare row word 74268 512 false = true ∧ fastPackedPositive row word 74268 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74780 : fastPackedCompare row word 74780 512 false = true ∧ fastPackedPositive row word 74780 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75292 : fastPackedCompare row word 75292 512 false = true ∧ fastPackedPositive row word 75292 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
