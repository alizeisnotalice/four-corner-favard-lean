import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window88080 : fastPackedCompare row word 88080 512 true = true ∧ fastPackedPositive row word 88080 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88592 : fastPackedCompare row word 88592 512 true = true ∧ fastPackedPositive row word 88592 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89104 : fastPackedCompare row word 89104 512 true = true ∧ fastPackedPositive row word 89104 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89616 : fastPackedCompare row word 89616 512 true = true ∧ fastPackedPositive row word 89616 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
