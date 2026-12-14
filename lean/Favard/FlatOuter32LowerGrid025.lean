import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window189449 : fastPackedCompare row word 189449 1024 false = true ∧ fastPackedPositive row word 189449 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190473 : fastPackedCompare row word 190473 1024 false = true ∧ fastPackedPositive row word 190473 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window191497 : fastPackedCompare row word 191497 1024 false = true ∧ fastPackedPositive row word 191497 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192521 : fastPackedCompare row word 192521 1024 false = true ∧ fastPackedPositive row word 192521 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window193545 : fastPackedCompare row word 193545 1024 false = true ∧ fastPackedPositive row word 193545 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194569 : fastPackedCompare row word 194569 1024 false = true ∧ fastPackedPositive row word 194569 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195593 : fastPackedCompare row word 195593 1015 false = true ∧ fastPackedPositive row word 195593 1015 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 1024 false = true ∧ fastPackedPositive row word 196608 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
