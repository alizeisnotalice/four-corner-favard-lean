import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 6 false = true ∧ fastPackedPositive row word 0 6 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6 : fastPackedCompare row word 6 1 false = true ∧ fastPackedPositive row word 6 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7 : fastPackedCompare row word 7 1 false = true ∧ fastPackedPositive row word 7 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8 : fastPackedCompare row word 8 512 false = true ∧ fastPackedPositive row word 8 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup12To16Lower
