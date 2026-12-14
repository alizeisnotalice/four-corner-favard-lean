import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window172546 : fastPackedCompare row word 172546 512 true = true ∧ fastPackedPositive row word 172546 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173058 : fastPackedCompare row word 173058 512 true = true ∧ fastPackedPositive row word 173058 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173570 : fastPackedCompare row word 173570 512 true = true ∧ fastPackedPositive row word 173570 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174082 : fastPackedCompare row word 174082 512 true = true ∧ fastPackedPositive row word 174082 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
