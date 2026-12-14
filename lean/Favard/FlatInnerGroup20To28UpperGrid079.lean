import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window148992 : fastPackedCompare row word 148992 512 true = true ∧ fastPackedPositive row word 148992 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window149504 : fastPackedCompare row word 149504 512 true = true ∧ fastPackedPositive row word 149504 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window150016 : fastPackedCompare row word 150016 512 true = true ∧ fastPackedPositive row word 150016 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window150528 : fastPackedCompare row word 150528 512 true = true ∧ fastPackedPositive row word 150528 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
