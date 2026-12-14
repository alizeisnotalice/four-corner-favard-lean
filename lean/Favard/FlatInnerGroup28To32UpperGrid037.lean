import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window69648 : fastPackedCompare row word 69648 512 true = true ∧ fastPackedPositive row word 69648 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70160 : fastPackedCompare row word 70160 512 true = true ∧ fastPackedPositive row word 70160 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70672 : fastPackedCompare row word 70672 512 true = true ∧ fastPackedPositive row word 70672 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71184 : fastPackedCompare row word 71184 512 true = true ∧ fastPackedPositive row word 71184 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
