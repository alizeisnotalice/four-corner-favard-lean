import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window213504 : fastPackedCompare row word 213504 512 false = true ∧ fastPackedPositive row word 213504 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window214016 : fastPackedCompare row word 214016 512 false = true ∧ fastPackedPositive row word 214016 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window214528 : fastPackedCompare row word 214528 512 false = true ∧ fastPackedPositive row word 214528 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window215040 : fastPackedCompare row word 215040 512 false = true ∧ fastPackedPositive row word 215040 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
