import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window223744 : fastPackedCompare row word 223744 512 false = true ∧ fastPackedPositive row word 223744 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window224256 : fastPackedCompare row word 224256 512 false = true ∧ fastPackedPositive row word 224256 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window224768 : fastPackedCompare row word 224768 512 false = true ∧ fastPackedPositive row word 224768 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window225280 : fastPackedCompare row word 225280 512 false = true ∧ fastPackedPositive row word 225280 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
