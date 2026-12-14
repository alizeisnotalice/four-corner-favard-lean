import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window135168 : fastPackedCompare row word 135168 1024 false = true ∧ fastPackedPositive row word 135168 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window136192 : fastPackedCompare row word 136192 1024 false = true ∧ fastPackedPositive row word 136192 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window137216 : fastPackedCompare row word 137216 1024 false = true ∧ fastPackedPositive row word 137216 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window138240 : fastPackedCompare row word 138240 1024 false = true ∧ fastPackedPositive row word 138240 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window139264 : fastPackedCompare row word 139264 1024 false = true ∧ fastPackedPositive row word 139264 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window140288 : fastPackedCompare row word 140288 1024 false = true ∧ fastPackedPositive row word 140288 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window141312 : fastPackedCompare row word 141312 1024 false = true ∧ fastPackedPositive row word 141312 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window142336 : fastPackedCompare row word 142336 1024 false = true ∧ fastPackedPositive row word 142336 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
