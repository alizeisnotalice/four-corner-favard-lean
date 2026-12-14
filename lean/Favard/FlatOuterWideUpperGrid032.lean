import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window52238 : fastPackedCompare row word 52238 512 true = true ∧ fastPackedPositive row word 52238 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52750 : fastPackedCompare row word 52750 512 true = true ∧ fastPackedPositive row word 52750 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53262 : fastPackedCompare row word 53262 512 true = true ∧ fastPackedPositive row word 53262 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53774 : fastPackedCompare row word 53774 512 true = true ∧ fastPackedPositive row word 53774 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
