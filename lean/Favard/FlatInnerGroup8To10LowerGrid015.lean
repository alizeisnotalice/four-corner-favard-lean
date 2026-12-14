import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window29701 : fastPackedCompare row word 29701 512 false = true ∧ fastPackedPositive row word 29701 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30213 : fastPackedCompare row word 30213 512 false = true ∧ fastPackedPositive row word 30213 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30725 : fastPackedCompare row word 30725 512 false = true ∧ fastPackedPositive row word 30725 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31237 : fastPackedCompare row word 31237 512 false = true ∧ fastPackedPositive row word 31237 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
