import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window147456 : fastPackedCompare row word 147456 512 true = true ∧ fastPackedPositive row word 147456 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window147968 : fastPackedCompare row word 147968 512 true = true ∧ fastPackedPositive row word 147968 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window148480 : fastPackedCompare row word 148480 512 true = true ∧ fastPackedPositive row word 148480 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window148992 : fastPackedCompare row word 148992 512 true = true ∧ fastPackedPositive row word 148992 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
