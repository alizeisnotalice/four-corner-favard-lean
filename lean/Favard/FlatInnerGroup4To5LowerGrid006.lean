import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window11267 : fastPackedCompare row word 11267 512 false = true ∧ fastPackedPositive row word 11267 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11779 : fastPackedCompare row word 11779 512 false = true ∧ fastPackedPositive row word 11779 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12291 : fastPackedCompare row word 12291 512 false = true ∧ fastPackedPositive row word 12291 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12803 : fastPackedCompare row word 12803 512 false = true ∧ fastPackedPositive row word 12803 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
