import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window172547 : fastPackedCompare row word 172547 512 false = true ∧ fastPackedPositive row word 172547 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173059 : fastPackedCompare row word 173059 512 false = true ∧ fastPackedPositive row word 173059 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173571 : fastPackedCompare row word 173571 512 false = true ∧ fastPackedPositive row word 173571 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174083 : fastPackedCompare row word 174083 512 false = true ∧ fastPackedPositive row word 174083 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
