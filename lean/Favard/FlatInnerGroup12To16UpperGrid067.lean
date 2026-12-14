import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window129540 : fastPackedCompare row word 129540 512 true = true ∧ fastPackedPositive row word 129540 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130052 : fastPackedCompare row word 130052 512 true = true ∧ fastPackedPositive row word 130052 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130564 : fastPackedCompare row word 130564 508 true = true ∧ fastPackedPositive row word 130564 508 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131072 : fastPackedCompare row word 131072 512 true = true ∧ fastPackedPositive row word 131072 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
