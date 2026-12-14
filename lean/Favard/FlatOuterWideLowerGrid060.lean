import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window96284 : fastPackedCompare row word 96284 512 false = true ∧ fastPackedPositive row word 96284 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96796 : fastPackedCompare row word 96796 512 false = true ∧ fastPackedPositive row word 96796 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97308 : fastPackedCompare row word 97308 512 false = true ∧ fastPackedPositive row word 97308 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97820 : fastPackedCompare row word 97820 470 false = true ∧ fastPackedPositive row word 97820 470 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
