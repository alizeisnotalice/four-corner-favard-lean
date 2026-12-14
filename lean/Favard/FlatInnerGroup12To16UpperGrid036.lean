import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window67592 : fastPackedCompare row word 67592 512 true = true ∧ fastPackedPositive row word 67592 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68104 : fastPackedCompare row word 68104 512 true = true ∧ fastPackedPositive row word 68104 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68616 : fastPackedCompare row word 68616 512 true = true ∧ fastPackedPositive row word 68616 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window69128 : fastPackedCompare row word 69128 512 true = true ∧ fastPackedPositive row word 69128 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
