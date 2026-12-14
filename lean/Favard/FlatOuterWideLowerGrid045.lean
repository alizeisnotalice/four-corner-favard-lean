import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window65564 : fastPackedCompare row word 65564 512 false = true ∧ fastPackedPositive row word 65564 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66076 : fastPackedCompare row word 66076 512 false = true ∧ fastPackedPositive row word 66076 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66588 : fastPackedCompare row word 66588 512 false = true ∧ fastPackedPositive row word 66588 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67100 : fastPackedCompare row word 67100 512 false = true ∧ fastPackedPositive row word 67100 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
