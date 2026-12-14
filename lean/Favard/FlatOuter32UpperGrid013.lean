import Favard.FlatOuter32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Upper
open FlatLanes

theorem window97297 : fastPackedCompare row word 97297 998 true = true ∧ fastPackedPositive row word 97297 998 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98295 : fastPackedCompare row word 98295 1 true = true ∧ fastPackedPositive row word 98295 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98296 : fastPackedCompare row word 98296 16 true = true ∧ fastPackedPositive row word 98296 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98312 : fastPackedCompare row word 98312 1 true = true ∧ fastPackedPositive row word 98312 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98313 : fastPackedCompare row word 98313 1024 true = true ∧ fastPackedPositive row word 98313 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99337 : fastPackedCompare row word 99337 1024 true = true ∧ fastPackedPositive row word 99337 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100361 : fastPackedCompare row word 100361 1024 true = true ∧ fastPackedPositive row word 100361 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101385 : fastPackedCompare row word 101385 1024 true = true ∧ fastPackedPositive row word 101385 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Upper
