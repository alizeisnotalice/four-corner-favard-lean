import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window48132 : fastPackedCompare row word 48132 512 true = true ∧ fastPackedPositive row word 48132 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window48644 : fastPackedCompare row word 48644 512 true = true ∧ fastPackedPositive row word 48644 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49156 : fastPackedCompare row word 49156 512 true = true ∧ fastPackedPositive row word 49156 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49668 : fastPackedCompare row word 49668 512 true = true ∧ fastPackedPositive row word 49668 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
