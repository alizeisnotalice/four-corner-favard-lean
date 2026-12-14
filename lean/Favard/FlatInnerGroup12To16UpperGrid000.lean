import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window0 : fastPackedCompare row word 0 6 true = true ∧ fastPackedPositive row word 0 6 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6 : fastPackedCompare row word 6 1 true = true ∧ fastPackedPositive row word 6 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7 : fastPackedCompare row word 7 1 true = true ∧ fastPackedPositive row word 7 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8 : fastPackedCompare row word 8 512 true = true ∧ fastPackedPositive row word 8 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
