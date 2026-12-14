import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window41998 : fastPackedCompare row word 41998 512 false = true ∧ fastPackedPositive row word 41998 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window42510 : fastPackedCompare row word 42510 512 false = true ∧ fastPackedPositive row word 42510 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43022 : fastPackedCompare row word 43022 512 false = true ∧ fastPackedPositive row word 43022 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43534 : fastPackedCompare row word 43534 512 false = true ∧ fastPackedPositive row word 43534 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
