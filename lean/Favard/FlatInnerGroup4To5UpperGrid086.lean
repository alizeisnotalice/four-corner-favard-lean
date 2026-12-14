import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window168450 : fastPackedCompare row word 168450 512 true = true ∧ fastPackedPositive row word 168450 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168962 : fastPackedCompare row word 168962 512 true = true ∧ fastPackedPositive row word 168962 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169474 : fastPackedCompare row word 169474 512 true = true ∧ fastPackedPositive row word 169474 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169986 : fastPackedCompare row word 169986 512 true = true ∧ fastPackedPositive row word 169986 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
