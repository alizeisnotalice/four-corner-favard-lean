import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window7174 : fastPackedCompare row word 7174 512 true = true ∧ fastPackedPositive row word 7174 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7686 : fastPackedCompare row word 7686 512 true = true ∧ fastPackedPositive row word 7686 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8198 : fastPackedCompare row word 8198 512 true = true ∧ fastPackedPositive row word 8198 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8710 : fastPackedCompare row word 8710 512 true = true ∧ fastPackedPositive row word 8710 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
