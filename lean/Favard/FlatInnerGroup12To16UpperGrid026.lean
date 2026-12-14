import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window50180 : fastPackedCompare row word 50180 512 true = true ∧ fastPackedPositive row word 50180 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50692 : fastPackedCompare row word 50692 512 true = true ∧ fastPackedPositive row word 50692 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51204 : fastPackedCompare row word 51204 512 true = true ∧ fastPackedPositive row word 51204 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51716 : fastPackedCompare row word 51716 512 true = true ∧ fastPackedPositive row word 51716 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
