import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window187400 : fastPackedCompare row word 187400 512 false = true ∧ fastPackedPositive row word 187400 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187912 : fastPackedCompare row word 187912 512 false = true ∧ fastPackedPositive row word 187912 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188424 : fastPackedCompare row word 188424 512 false = true ∧ fastPackedPositive row word 188424 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188936 : fastPackedCompare row word 188936 512 false = true ∧ fastPackedPositive row word 188936 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
