import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window75786 : fastPackedCompare row word 75786 512 false = true ∧ fastPackedPositive row word 75786 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76298 : fastPackedCompare row word 76298 512 false = true ∧ fastPackedPositive row word 76298 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76810 : fastPackedCompare row word 76810 512 false = true ∧ fastPackedPositive row word 76810 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window77322 : fastPackedCompare row word 77322 512 false = true ∧ fastPackedPositive row word 77322 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
