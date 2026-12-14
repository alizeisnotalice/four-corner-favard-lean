import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window163848 : fastPackedCompare row word 163848 1 false = true ∧ fastPackedPositive row word 163848 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163849 : fastPackedCompare row word 163849 1 false = true ∧ fastPackedPositive row word 163849 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163850 : fastPackedCompare row word 163850 1 false = true ∧ fastPackedPositive row word 163850 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163851 : fastPackedCompare row word 163851 1 false = true ∧ fastPackedPositive row word 163851 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
