import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window185358 : fastPackedCompare row word 185358 512 false = true ∧ fastPackedPositive row word 185358 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185870 : fastPackedCompare row word 185870 512 false = true ∧ fastPackedPositive row word 185870 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186382 : fastPackedCompare row word 186382 512 false = true ∧ fastPackedPositive row word 186382 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186894 : fastPackedCompare row word 186894 512 false = true ∧ fastPackedPositive row word 186894 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
