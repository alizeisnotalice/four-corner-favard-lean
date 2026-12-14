import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window73221 : fastPackedCompare row word 73221 512 false = true ∧ fastPackedPositive row word 73221 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73733 : fastPackedCompare row word 73733 512 false = true ∧ fastPackedPositive row word 73733 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74245 : fastPackedCompare row word 74245 512 false = true ∧ fastPackedPositive row word 74245 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74757 : fastPackedCompare row word 74757 512 false = true ∧ fastPackedPositive row word 74757 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
