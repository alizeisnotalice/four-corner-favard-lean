import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window96264 : fastPackedCompare row word 96264 512 true = true ∧ fastPackedPositive row word 96264 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96776 : fastPackedCompare row word 96776 512 true = true ∧ fastPackedPositive row word 96776 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97288 : fastPackedCompare row word 97288 512 true = true ∧ fastPackedPositive row word 97288 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97800 : fastPackedCompare row word 97800 500 true = true ∧ fastPackedPositive row word 97800 500 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
