import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window92176 : fastPackedCompare row word 92176 512 true = true ∧ fastPackedPositive row word 92176 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92688 : fastPackedCompare row word 92688 512 true = true ∧ fastPackedPositive row word 92688 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93200 : fastPackedCompare row word 93200 512 true = true ∧ fastPackedPositive row word 93200 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93712 : fastPackedCompare row word 93712 512 true = true ∧ fastPackedPositive row word 93712 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
