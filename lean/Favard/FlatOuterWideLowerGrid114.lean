import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window193550 : fastPackedCompare row word 193550 512 false = true ∧ fastPackedPositive row word 193550 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194062 : fastPackedCompare row word 194062 512 false = true ∧ fastPackedPositive row word 194062 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194574 : fastPackedCompare row word 194574 512 false = true ∧ fastPackedPositive row word 194574 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195086 : fastPackedCompare row word 195086 512 false = true ∧ fastPackedPositive row word 195086 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
