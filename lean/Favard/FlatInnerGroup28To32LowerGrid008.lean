import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window14864 : fastPackedCompare row word 14864 512 false = true ∧ fastPackedPositive row word 14864 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15376 : fastPackedCompare row word 15376 512 false = true ∧ fastPackedPositive row word 15376 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15888 : fastPackedCompare row word 15888 512 false = true ∧ fastPackedPositive row word 15888 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16400 : fastPackedCompare row word 16400 512 false = true ∧ fastPackedPositive row word 16400 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
