import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window65560 : fastPackedCompare row word 65560 1 false = true ∧ fastPackedPositive row word 65560 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65561 : fastPackedCompare row word 65561 1 false = true ∧ fastPackedPositive row word 65561 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65562 : fastPackedCompare row word 65562 1 false = true ∧ fastPackedPositive row word 65562 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65563 : fastPackedCompare row word 65563 1 false = true ∧ fastPackedPositive row word 65563 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
