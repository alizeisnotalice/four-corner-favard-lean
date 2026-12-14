import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window126978 : fastPackedCompare row word 126978 512 true = true ∧ fastPackedPositive row word 126978 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window127490 : fastPackedCompare row word 127490 512 true = true ∧ fastPackedPositive row word 127490 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128002 : fastPackedCompare row word 128002 512 true = true ∧ fastPackedPositive row word 128002 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128514 : fastPackedCompare row word 128514 512 true = true ∧ fastPackedPositive row word 128514 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
