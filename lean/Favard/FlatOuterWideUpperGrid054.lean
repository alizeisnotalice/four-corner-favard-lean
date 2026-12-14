import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window83996 : fastPackedCompare row word 83996 512 true = true ∧ fastPackedPositive row word 83996 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84508 : fastPackedCompare row word 84508 512 true = true ∧ fastPackedPositive row word 84508 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85020 : fastPackedCompare row word 85020 512 true = true ∧ fastPackedPositive row word 85020 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85532 : fastPackedCompare row word 85532 512 true = true ∧ fastPackedPositive row word 85532 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
