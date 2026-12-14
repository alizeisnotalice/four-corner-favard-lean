import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window193540 : fastPackedCompare row word 193540 512 true = true ∧ fastPackedPositive row word 193540 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194052 : fastPackedCompare row word 194052 512 true = true ∧ fastPackedPositive row word 194052 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194564 : fastPackedCompare row word 194564 512 true = true ∧ fastPackedPositive row word 194564 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195076 : fastPackedCompare row word 195076 512 true = true ∧ fastPackedPositive row word 195076 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
