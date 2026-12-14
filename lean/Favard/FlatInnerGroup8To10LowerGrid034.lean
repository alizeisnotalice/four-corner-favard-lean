import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window65540 : fastPackedCompare row word 65540 1 false = true ∧ fastPackedPositive row word 65540 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65541 : fastPackedCompare row word 65541 512 false = true ∧ fastPackedPositive row word 65541 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66053 : fastPackedCompare row word 66053 512 false = true ∧ fastPackedPositive row word 66053 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66565 : fastPackedCompare row word 66565 512 false = true ∧ fastPackedPositive row word 66565 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
