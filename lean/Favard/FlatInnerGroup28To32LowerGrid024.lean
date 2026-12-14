import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window46088 : fastPackedCompare row word 46088 512 false = true ∧ fastPackedPositive row word 46088 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window46600 : fastPackedCompare row word 46600 512 false = true ∧ fastPackedPositive row word 46600 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47112 : fastPackedCompare row word 47112 512 false = true ∧ fastPackedPositive row word 47112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47624 : fastPackedCompare row word 47624 512 false = true ∧ fastPackedPositive row word 47624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
