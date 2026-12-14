import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window9756 : fastPackedCompare row word 9756 512 false = true ∧ fastPackedPositive row word 9756 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10268 : fastPackedCompare row word 10268 512 false = true ∧ fastPackedPositive row word 10268 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10780 : fastPackedCompare row word 10780 512 false = true ∧ fastPackedPositive row word 10780 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11292 : fastPackedCompare row word 11292 512 false = true ∧ fastPackedPositive row word 11292 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
