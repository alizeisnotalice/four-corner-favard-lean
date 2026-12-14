import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window44036 : fastPackedCompare row word 44036 512 true = true ∧ fastPackedPositive row word 44036 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window44548 : fastPackedCompare row word 44548 512 true = true ∧ fastPackedPositive row word 44548 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45060 : fastPackedCompare row word 45060 512 true = true ∧ fastPackedPositive row word 45060 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45572 : fastPackedCompare row word 45572 512 true = true ∧ fastPackedPositive row word 45572 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
