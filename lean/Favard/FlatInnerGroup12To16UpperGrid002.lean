import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window2568 : fastPackedCompare row word 2568 512 true = true ∧ fastPackedPositive row word 2568 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3080 : fastPackedCompare row word 3080 512 true = true ∧ fastPackedPositive row word 3080 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3592 : fastPackedCompare row word 3592 512 true = true ∧ fastPackedPositive row word 3592 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4104 : fastPackedCompare row word 4104 512 true = true ∧ fastPackedPositive row word 4104 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
