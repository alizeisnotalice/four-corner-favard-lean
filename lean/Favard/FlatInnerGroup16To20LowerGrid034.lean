import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window65528 : fastPackedCompare row word 65528 8 false = true ∧ fastPackedPositive row word 65528 8 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 8 false = true ∧ fastPackedPositive row word 65536 8 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65544 : fastPackedCompare row word 65544 1 false = true ∧ fastPackedPositive row word 65544 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65545 : fastPackedCompare row word 65545 1 false = true ∧ fastPackedPositive row word 65545 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
