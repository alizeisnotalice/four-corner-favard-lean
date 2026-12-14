import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window69660 : fastPackedCompare row word 69660 512 false = true ∧ fastPackedPositive row word 69660 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70172 : fastPackedCompare row word 70172 512 false = true ∧ fastPackedPositive row word 70172 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70684 : fastPackedCompare row word 70684 512 false = true ∧ fastPackedPositive row word 70684 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71196 : fastPackedCompare row word 71196 512 false = true ∧ fastPackedPositive row word 71196 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
