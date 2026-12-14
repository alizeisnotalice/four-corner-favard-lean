import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window102409 : fastPackedCompare row word 102409 1024 false = true ∧ fastPackedPositive row word 102409 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103433 : fastPackedCompare row word 103433 1024 false = true ∧ fastPackedPositive row word 103433 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104457 : fastPackedCompare row word 104457 1024 false = true ∧ fastPackedPositive row word 104457 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105481 : fastPackedCompare row word 105481 1024 false = true ∧ fastPackedPositive row word 105481 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window106505 : fastPackedCompare row word 106505 1024 false = true ∧ fastPackedPositive row word 106505 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107529 : fastPackedCompare row word 107529 1024 false = true ∧ fastPackedPositive row word 107529 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108553 : fastPackedCompare row word 108553 1024 false = true ∧ fastPackedPositive row word 108553 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109577 : fastPackedCompare row word 109577 1024 false = true ∧ fastPackedPositive row word 109577 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
