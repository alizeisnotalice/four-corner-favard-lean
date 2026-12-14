import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window185352 : fastPackedCompare row word 185352 512 false = true ∧ fastPackedPositive row word 185352 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185864 : fastPackedCompare row word 185864 512 false = true ∧ fastPackedPositive row word 185864 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186376 : fastPackedCompare row word 186376 512 false = true ∧ fastPackedPositive row word 186376 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186888 : fastPackedCompare row word 186888 512 false = true ∧ fastPackedPositive row word 186888 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
