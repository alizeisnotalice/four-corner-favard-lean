import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window115205 : fastPackedCompare row word 115205 512 false = true ∧ fastPackedPositive row word 115205 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115717 : fastPackedCompare row word 115717 512 false = true ∧ fastPackedPositive row word 115717 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116229 : fastPackedCompare row word 116229 512 false = true ∧ fastPackedPositive row word 116229 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116741 : fastPackedCompare row word 116741 512 false = true ∧ fastPackedPositive row word 116741 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
