import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window155136 : fastPackedCompare row word 155136 512 false = true ∧ fastPackedPositive row word 155136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window155648 : fastPackedCompare row word 155648 512 false = true ∧ fastPackedPositive row word 155648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window156160 : fastPackedCompare row word 156160 512 false = true ∧ fastPackedPositive row word 156160 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window156672 : fastPackedCompare row word 156672 512 false = true ∧ fastPackedPositive row word 156672 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
