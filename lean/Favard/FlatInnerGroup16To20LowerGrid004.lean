import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window6666 : fastPackedCompare row word 6666 512 false = true ∧ fastPackedPositive row word 6666 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7178 : fastPackedCompare row word 7178 512 false = true ∧ fastPackedPositive row word 7178 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7690 : fastPackedCompare row word 7690 512 false = true ∧ fastPackedPositive row word 7690 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8202 : fastPackedCompare row word 8202 512 false = true ∧ fastPackedPositive row word 8202 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
