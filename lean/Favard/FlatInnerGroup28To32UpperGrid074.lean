import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window143872 : fastPackedCompare row word 143872 512 true = true ∧ fastPackedPositive row word 143872 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window144384 : fastPackedCompare row word 144384 512 true = true ∧ fastPackedPositive row word 144384 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window144896 : fastPackedCompare row word 144896 512 true = true ∧ fastPackedPositive row word 144896 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window145408 : fastPackedCompare row word 145408 512 true = true ∧ fastPackedPositive row word 145408 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
