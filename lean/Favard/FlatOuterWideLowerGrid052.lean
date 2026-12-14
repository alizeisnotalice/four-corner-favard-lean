import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window79900 : fastPackedCompare row word 79900 512 false = true ∧ fastPackedPositive row word 79900 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80412 : fastPackedCompare row word 80412 512 false = true ∧ fastPackedPositive row word 80412 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80924 : fastPackedCompare row word 80924 512 false = true ∧ fastPackedPositive row word 80924 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81436 : fastPackedCompare row word 81436 512 false = true ∧ fastPackedPositive row word 81436 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
