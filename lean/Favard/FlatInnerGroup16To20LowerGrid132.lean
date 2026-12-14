import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window261120 : fastPackedCompare row word 261120 512 false = true ∧ fastPackedPositive row word 261120 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window261632 : fastPackedCompare row word 261632 512 false = true ∧ fastPackedPositive row word 261632 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
