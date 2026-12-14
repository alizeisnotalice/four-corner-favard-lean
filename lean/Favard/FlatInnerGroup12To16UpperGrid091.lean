import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window177156 : fastPackedCompare row word 177156 512 true = true ∧ fastPackedPositive row word 177156 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177668 : fastPackedCompare row word 177668 512 true = true ∧ fastPackedPositive row word 177668 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178180 : fastPackedCompare row word 178180 512 true = true ∧ fastPackedPositive row word 178180 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178692 : fastPackedCompare row word 178692 512 true = true ∧ fastPackedPositive row word 178692 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
