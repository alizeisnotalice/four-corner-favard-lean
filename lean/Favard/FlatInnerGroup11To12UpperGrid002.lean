import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window3078 : fastPackedCompare row word 3078 512 true = true ∧ fastPackedPositive row word 3078 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3590 : fastPackedCompare row word 3590 512 true = true ∧ fastPackedPositive row word 3590 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4102 : fastPackedCompare row word 4102 512 true = true ∧ fastPackedPositive row word 4102 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4614 : fastPackedCompare row word 4614 512 true = true ∧ fastPackedPositive row word 4614 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
