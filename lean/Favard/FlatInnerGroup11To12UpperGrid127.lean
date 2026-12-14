import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window252416 : fastPackedCompare row word 252416 512 true = true ∧ fastPackedPositive row word 252416 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window252928 : fastPackedCompare row word 252928 512 true = true ∧ fastPackedPositive row word 252928 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window253440 : fastPackedCompare row word 253440 512 true = true ∧ fastPackedPositive row word 253440 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window253952 : fastPackedCompare row word 253952 512 true = true ∧ fastPackedPositive row word 253952 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
