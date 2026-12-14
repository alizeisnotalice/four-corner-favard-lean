import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window29699 : fastPackedCompare row word 29699 512 false = true ∧ fastPackedPositive row word 29699 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30211 : fastPackedCompare row word 30211 512 false = true ∧ fastPackedPositive row word 30211 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30723 : fastPackedCompare row word 30723 512 false = true ∧ fastPackedPositive row word 30723 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31235 : fastPackedCompare row word 31235 512 false = true ∧ fastPackedPositive row word 31235 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
