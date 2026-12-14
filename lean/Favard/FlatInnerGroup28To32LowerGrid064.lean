import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window123400 : fastPackedCompare row word 123400 512 false = true ∧ fastPackedPositive row word 123400 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123912 : fastPackedCompare row word 123912 512 false = true ∧ fastPackedPositive row word 123912 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124424 : fastPackedCompare row word 124424 512 false = true ∧ fastPackedPositive row word 124424 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124936 : fastPackedCompare row word 124936 512 false = true ∧ fastPackedPositive row word 124936 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
