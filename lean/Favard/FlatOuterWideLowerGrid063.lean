import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window98313 : fastPackedCompare row word 98313 1 false = true ∧ fastPackedPositive row word 98313 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98314 : fastPackedCompare row word 98314 1 false = true ∧ fastPackedPositive row word 98314 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98315 : fastPackedCompare row word 98315 1 false = true ∧ fastPackedPositive row word 98315 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98316 : fastPackedCompare row word 98316 1 false = true ∧ fastPackedPositive row word 98316 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
