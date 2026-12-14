import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window32757 : fastPackedCompare row word 32757 1 false = true ∧ fastPackedPositive row word 32757 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32758 : fastPackedCompare row word 32758 1 false = true ∧ fastPackedPositive row word 32758 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32759 : fastPackedCompare row word 32759 1 false = true ∧ fastPackedPositive row word 32759 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32760 : fastPackedCompare row word 32760 16 false = true ∧ fastPackedPositive row word 32760 16 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
