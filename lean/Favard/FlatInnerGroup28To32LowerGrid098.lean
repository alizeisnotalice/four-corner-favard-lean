import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window191496 : fastPackedCompare row word 191496 512 false = true ∧ fastPackedPositive row word 191496 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192008 : fastPackedCompare row word 192008 512 false = true ∧ fastPackedPositive row word 192008 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192520 : fastPackedCompare row word 192520 512 false = true ∧ fastPackedPositive row word 192520 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window193032 : fastPackedCompare row word 193032 512 false = true ∧ fastPackedPositive row word 193032 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
