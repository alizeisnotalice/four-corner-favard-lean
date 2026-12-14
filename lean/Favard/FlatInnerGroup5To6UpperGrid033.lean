import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window65026 : fastPackedCompare row word 65026 507 true = true ∧ fastPackedPositive row word 65026 507 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65533 : fastPackedCompare row word 65533 1 true = true ∧ fastPackedPositive row word 65533 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65534 : fastPackedCompare row word 65534 2 true = true ∧ fastPackedPositive row word 65534 2 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 2 true = true ∧ fastPackedPositive row word 65536 2 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
