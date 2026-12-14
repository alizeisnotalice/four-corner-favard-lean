import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window36354 : fastPackedCompare row word 36354 512 false = true ∧ fastPackedPositive row word 36354 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36866 : fastPackedCompare row word 36866 512 false = true ∧ fastPackedPositive row word 36866 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37378 : fastPackedCompare row word 37378 512 false = true ∧ fastPackedPositive row word 37378 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37890 : fastPackedCompare row word 37890 512 false = true ∧ fastPackedPositive row word 37890 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
