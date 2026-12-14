import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window173065 : fastPackedCompare row word 173065 1024 false = true ∧ fastPackedPositive row word 173065 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174089 : fastPackedCompare row word 174089 1024 false = true ∧ fastPackedPositive row word 174089 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175113 : fastPackedCompare row word 175113 1024 false = true ∧ fastPackedPositive row word 175113 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176137 : fastPackedCompare row word 176137 1024 false = true ∧ fastPackedPositive row word 176137 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177161 : fastPackedCompare row word 177161 1024 false = true ∧ fastPackedPositive row word 177161 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178185 : fastPackedCompare row word 178185 1024 false = true ∧ fastPackedPositive row word 178185 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179209 : fastPackedCompare row word 179209 1024 false = true ∧ fastPackedPositive row word 179209 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180233 : fastPackedCompare row word 180233 1024 false = true ∧ fastPackedPositive row word 180233 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
