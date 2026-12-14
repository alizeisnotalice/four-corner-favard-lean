import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window119304 : fastPackedCompare row word 119304 512 false = true ∧ fastPackedPositive row word 119304 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window119816 : fastPackedCompare row word 119816 512 false = true ∧ fastPackedPositive row word 119816 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120328 : fastPackedCompare row word 120328 512 false = true ∧ fastPackedPositive row word 120328 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120840 : fastPackedCompare row word 120840 512 false = true ∧ fastPackedPositive row word 120840 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
