import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window13315 : fastPackedCompare row word 13315 512 false = true ∧ fastPackedPositive row word 13315 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13827 : fastPackedCompare row word 13827 512 false = true ∧ fastPackedPositive row word 13827 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14339 : fastPackedCompare row word 14339 512 false = true ∧ fastPackedPositive row word 14339 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14851 : fastPackedCompare row word 14851 512 false = true ∧ fastPackedPositive row word 14851 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
