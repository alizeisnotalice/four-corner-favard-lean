import Favard.FlatOuter54Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter54Upper
open FlatLanes

theorem window0 : fastPackedCompare row word 0 27 true = true ∧ fastPackedPositive row word 0 27 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27 : fastPackedCompare row word 27 1 true = true ∧ fastPackedPositive row word 27 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28 : fastPackedCompare row word 28 1024 true = true ∧ fastPackedPositive row word 28 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1052 : fastPackedCompare row word 1052 1024 true = true ∧ fastPackedPositive row word 1052 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2076 : fastPackedCompare row word 2076 1024 true = true ∧ fastPackedPositive row word 2076 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3100 : fastPackedCompare row word 3100 1024 true = true ∧ fastPackedPositive row word 3100 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4124 : fastPackedCompare row word 4124 1024 true = true ∧ fastPackedPositive row word 4124 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5148 : fastPackedCompare row word 5148 1024 true = true ∧ fastPackedPositive row word 5148 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter54Upper
