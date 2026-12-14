import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window88092 : fastPackedCompare row word 88092 512 false = true ∧ fastPackedPositive row word 88092 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88604 : fastPackedCompare row word 88604 512 false = true ∧ fastPackedPositive row word 88604 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89116 : fastPackedCompare row word 89116 512 false = true ∧ fastPackedPositive row word 89116 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89628 : fastPackedCompare row word 89628 512 false = true ∧ fastPackedPositive row word 89628 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
