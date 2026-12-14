import Favard.FlatOuter32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Upper
open FlatLanes

theorem window65552 : fastPackedCompare row word 65552 1 true = true ∧ fastPackedPositive row word 65552 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65553 : fastPackedCompare row word 65553 1024 true = true ∧ fastPackedPositive row word 65553 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66577 : fastPackedCompare row word 66577 1024 true = true ∧ fastPackedPositive row word 66577 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67601 : fastPackedCompare row word 67601 1024 true = true ∧ fastPackedPositive row word 67601 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68625 : fastPackedCompare row word 68625 1024 true = true ∧ fastPackedPositive row word 68625 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window69649 : fastPackedCompare row word 69649 1024 true = true ∧ fastPackedPositive row word 69649 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70673 : fastPackedCompare row word 70673 1024 true = true ∧ fastPackedPositive row word 70673 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71697 : fastPackedCompare row word 71697 1024 true = true ∧ fastPackedPositive row word 71697 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Upper
