import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window110094 : fastPackedCompare row word 110094 512 false = true ∧ fastPackedPositive row word 110094 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110606 : fastPackedCompare row word 110606 512 false = true ∧ fastPackedPositive row word 110606 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111118 : fastPackedCompare row word 111118 512 false = true ∧ fastPackedPositive row word 111118 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111630 : fastPackedCompare row word 111630 512 false = true ∧ fastPackedPositive row word 111630 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
