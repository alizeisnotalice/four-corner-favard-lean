import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window90120 : fastPackedCompare row word 90120 512 true = true ∧ fastPackedPositive row word 90120 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90632 : fastPackedCompare row word 90632 512 true = true ∧ fastPackedPositive row word 90632 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91144 : fastPackedCompare row word 91144 512 true = true ∧ fastPackedPositive row word 91144 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91656 : fastPackedCompare row word 91656 512 true = true ∧ fastPackedPositive row word 91656 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
