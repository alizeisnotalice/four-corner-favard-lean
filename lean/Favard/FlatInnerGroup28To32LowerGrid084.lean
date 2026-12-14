import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window163833 : fastPackedCompare row word 163833 14 false = true ∧ fastPackedPositive row word 163833 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163847 : fastPackedCompare row word 163847 1 false = true ∧ fastPackedPositive row word 163847 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163848 : fastPackedCompare row word 163848 512 false = true ∧ fastPackedPositive row word 163848 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window164360 : fastPackedCompare row word 164360 512 false = true ∧ fastPackedPositive row word 164360 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
