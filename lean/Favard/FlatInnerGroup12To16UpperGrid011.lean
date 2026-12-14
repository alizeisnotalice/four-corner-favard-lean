import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window21000 : fastPackedCompare row word 21000 512 true = true ∧ fastPackedPositive row word 21000 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21512 : fastPackedCompare row word 21512 512 true = true ∧ fastPackedPositive row word 21512 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22024 : fastPackedCompare row word 22024 512 true = true ∧ fastPackedPositive row word 22024 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22536 : fastPackedCompare row word 22536 512 true = true ∧ fastPackedPositive row word 22536 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
