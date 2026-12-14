import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window24092 : fastPackedCompare row word 24092 512 false = true ∧ fastPackedPositive row word 24092 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24604 : fastPackedCompare row word 24604 512 false = true ∧ fastPackedPositive row word 24604 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25116 : fastPackedCompare row word 25116 512 false = true ∧ fastPackedPositive row word 25116 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25628 : fastPackedCompare row word 25628 512 false = true ∧ fastPackedPositive row word 25628 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
