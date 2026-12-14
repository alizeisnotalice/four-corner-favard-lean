import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window2570 : fastPackedCompare row word 2570 512 false = true ∧ fastPackedPositive row word 2570 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3082 : fastPackedCompare row word 3082 512 false = true ∧ fastPackedPositive row word 3082 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3594 : fastPackedCompare row word 3594 512 false = true ∧ fastPackedPositive row word 3594 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4106 : fastPackedCompare row word 4106 512 false = true ∧ fastPackedPositive row word 4106 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
