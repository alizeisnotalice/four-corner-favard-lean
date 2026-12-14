import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window89105 : fastPackedCompare row word 89105 1024 false = true ∧ fastPackedPositive row word 89105 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90129 : fastPackedCompare row word 90129 1024 false = true ∧ fastPackedPositive row word 90129 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91153 : fastPackedCompare row word 91153 1024 false = true ∧ fastPackedPositive row word 91153 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92177 : fastPackedCompare row word 92177 1024 false = true ∧ fastPackedPositive row word 92177 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93201 : fastPackedCompare row word 93201 1024 false = true ∧ fastPackedPositive row word 93201 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94225 : fastPackedCompare row word 94225 1024 false = true ∧ fastPackedPositive row word 94225 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95249 : fastPackedCompare row word 95249 1024 false = true ∧ fastPackedPositive row word 95249 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96273 : fastPackedCompare row word 96273 1024 false = true ∧ fastPackedPositive row word 96273 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
