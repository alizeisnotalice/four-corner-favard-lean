import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window99854 : fastPackedCompare row word 99854 512 true = true ∧ fastPackedPositive row word 99854 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100366 : fastPackedCompare row word 100366 512 true = true ∧ fastPackedPositive row word 100366 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100878 : fastPackedCompare row word 100878 512 true = true ∧ fastPackedPositive row word 100878 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101390 : fastPackedCompare row word 101390 512 true = true ∧ fastPackedPositive row word 101390 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
