import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window87555 : fastPackedCompare row word 87555 512 true = true ∧ fastPackedPositive row word 87555 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88067 : fastPackedCompare row word 88067 512 true = true ∧ fastPackedPositive row word 88067 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88579 : fastPackedCompare row word 88579 512 true = true ∧ fastPackedPositive row word 88579 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89091 : fastPackedCompare row word 89091 512 true = true ∧ fastPackedPositive row word 89091 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
