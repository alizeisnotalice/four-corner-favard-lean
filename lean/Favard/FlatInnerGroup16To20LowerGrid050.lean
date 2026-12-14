import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window96266 : fastPackedCompare row word 96266 512 false = true ∧ fastPackedPositive row word 96266 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96778 : fastPackedCompare row word 96778 512 false = true ∧ fastPackedPositive row word 96778 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97290 : fastPackedCompare row word 97290 512 false = true ∧ fastPackedPositive row word 97290 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97802 : fastPackedCompare row word 97802 497 false = true ∧ fastPackedPositive row word 97802 497 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
