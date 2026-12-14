import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window189448 : fastPackedCompare row word 189448 512 false = true ∧ fastPackedPositive row word 189448 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window189960 : fastPackedCompare row word 189960 512 false = true ∧ fastPackedPositive row word 189960 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190472 : fastPackedCompare row word 190472 512 false = true ∧ fastPackedPositive row word 190472 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190984 : fastPackedCompare row word 190984 512 false = true ∧ fastPackedPositive row word 190984 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
