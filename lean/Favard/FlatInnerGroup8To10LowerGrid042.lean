import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window81413 : fastPackedCompare row word 81413 512 false = true ∧ fastPackedPositive row word 81413 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81925 : fastPackedCompare row word 81925 512 false = true ∧ fastPackedPositive row word 81925 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82437 : fastPackedCompare row word 82437 512 false = true ∧ fastPackedPositive row word 82437 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82949 : fastPackedCompare row word 82949 512 false = true ∧ fastPackedPositive row word 82949 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
