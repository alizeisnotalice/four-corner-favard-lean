import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window179205 : fastPackedCompare row word 179205 512 false = true ∧ fastPackedPositive row word 179205 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179717 : fastPackedCompare row word 179717 512 false = true ∧ fastPackedPositive row word 179717 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180229 : fastPackedCompare row word 180229 512 false = true ∧ fastPackedPositive row word 180229 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180741 : fastPackedCompare row word 180741 512 false = true ∧ fastPackedPositive row word 180741 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
