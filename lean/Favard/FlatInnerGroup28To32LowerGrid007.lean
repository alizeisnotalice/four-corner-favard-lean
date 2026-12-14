import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window12816 : fastPackedCompare row word 12816 512 false = true ∧ fastPackedPositive row word 12816 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13328 : fastPackedCompare row word 13328 512 false = true ∧ fastPackedPositive row word 13328 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13840 : fastPackedCompare row word 13840 512 false = true ∧ fastPackedPositive row word 13840 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14352 : fastPackedCompare row word 14352 512 false = true ∧ fastPackedPositive row word 14352 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
