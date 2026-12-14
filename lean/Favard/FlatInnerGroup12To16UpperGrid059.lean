import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window113156 : fastPackedCompare row word 113156 512 true = true ∧ fastPackedPositive row word 113156 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113668 : fastPackedCompare row word 113668 512 true = true ∧ fastPackedPositive row word 113668 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114180 : fastPackedCompare row word 114180 512 true = true ∧ fastPackedPositive row word 114180 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114692 : fastPackedCompare row word 114692 512 true = true ∧ fastPackedPositive row word 114692 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
