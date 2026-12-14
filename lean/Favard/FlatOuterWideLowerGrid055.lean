import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window86044 : fastPackedCompare row word 86044 512 false = true ∧ fastPackedPositive row word 86044 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86556 : fastPackedCompare row word 86556 512 false = true ∧ fastPackedPositive row word 86556 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87068 : fastPackedCompare row word 87068 512 false = true ∧ fastPackedPositive row word 87068 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87580 : fastPackedCompare row word 87580 512 false = true ∧ fastPackedPositive row word 87580 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
