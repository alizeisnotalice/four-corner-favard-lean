import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window95747 : fastPackedCompare row word 95747 512 true = true ∧ fastPackedPositive row word 95747 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96259 : fastPackedCompare row word 96259 512 true = true ∧ fastPackedPositive row word 96259 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96771 : fastPackedCompare row word 96771 512 true = true ∧ fastPackedPositive row word 96771 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97283 : fastPackedCompare row word 97283 512 true = true ∧ fastPackedPositive row word 97283 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
