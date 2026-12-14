import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window26140 : fastPackedCompare row word 26140 512 false = true ∧ fastPackedPositive row word 26140 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26652 : fastPackedCompare row word 26652 512 false = true ∧ fastPackedPositive row word 26652 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27164 : fastPackedCompare row word 27164 512 false = true ∧ fastPackedPositive row word 27164 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27676 : fastPackedCompare row word 27676 512 false = true ∧ fastPackedPositive row word 27676 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
