import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window98317 : fastPackedCompare row word 98317 1 true = true ∧ fastPackedPositive row word 98317 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98318 : fastPackedCompare row word 98318 512 true = true ∧ fastPackedPositive row word 98318 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98830 : fastPackedCompare row word 98830 512 true = true ∧ fastPackedPositive row word 98830 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99342 : fastPackedCompare row word 99342 512 true = true ∧ fastPackedPositive row word 99342 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
