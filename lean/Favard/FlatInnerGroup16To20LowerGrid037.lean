import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window69642 : fastPackedCompare row word 69642 512 false = true ∧ fastPackedPositive row word 69642 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70154 : fastPackedCompare row word 70154 512 false = true ∧ fastPackedPositive row word 70154 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70666 : fastPackedCompare row word 70666 512 false = true ∧ fastPackedPositive row word 70666 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71178 : fastPackedCompare row word 71178 512 false = true ∧ fastPackedPositive row word 71178 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
