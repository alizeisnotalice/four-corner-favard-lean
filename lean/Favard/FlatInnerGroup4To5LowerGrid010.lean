import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window19459 : fastPackedCompare row word 19459 512 false = true ∧ fastPackedPositive row word 19459 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19971 : fastPackedCompare row word 19971 512 false = true ∧ fastPackedPositive row word 19971 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20483 : fastPackedCompare row word 20483 512 false = true ∧ fastPackedPositive row word 20483 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20995 : fastPackedCompare row word 20995 512 false = true ∧ fastPackedPositive row word 20995 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
