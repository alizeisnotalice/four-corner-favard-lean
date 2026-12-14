import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window175108 : fastPackedCompare row word 175108 512 true = true ∧ fastPackedPositive row word 175108 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175620 : fastPackedCompare row word 175620 512 true = true ∧ fastPackedPositive row word 175620 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176132 : fastPackedCompare row word 176132 512 true = true ∧ fastPackedPositive row word 176132 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176644 : fastPackedCompare row word 176644 512 true = true ∧ fastPackedPositive row word 176644 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
