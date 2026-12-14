import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window156160 : fastPackedCompare row word 156160 512 false = true ∧ fastPackedPositive row word 156160 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window156672 : fastPackedCompare row word 156672 512 false = true ∧ fastPackedPositive row word 156672 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window157184 : fastPackedCompare row word 157184 512 false = true ∧ fastPackedPositive row word 157184 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window157696 : fastPackedCompare row word 157696 512 false = true ∧ fastPackedPositive row word 157696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
