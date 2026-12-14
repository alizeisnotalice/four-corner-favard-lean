import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window0 : fastPackedCompare row word 0 14 true = true ∧ fastPackedPositive row word 0 14 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14 : fastPackedCompare row word 14 1 true = true ∧ fastPackedPositive row word 14 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15 : fastPackedCompare row word 15 1 true = true ∧ fastPackedPositive row word 15 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16 : fastPackedCompare row word 16 512 true = true ∧ fastPackedPositive row word 16 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
