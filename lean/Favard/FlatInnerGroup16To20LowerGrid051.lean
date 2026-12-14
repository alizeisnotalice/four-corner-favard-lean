import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window98299 : fastPackedCompare row word 98299 1 false = true ∧ fastPackedPositive row word 98299 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98300 : fastPackedCompare row word 98300 8 false = true ∧ fastPackedPositive row word 98300 8 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98308 : fastPackedCompare row word 98308 1 false = true ∧ fastPackedPositive row word 98308 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98309 : fastPackedCompare row word 98309 512 false = true ∧ fastPackedPositive row word 98309 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
