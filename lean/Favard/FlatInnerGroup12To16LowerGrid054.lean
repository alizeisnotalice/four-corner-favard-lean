import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window102916 : fastPackedCompare row word 102916 512 false = true ∧ fastPackedPositive row word 102916 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103428 : fastPackedCompare row word 103428 512 false = true ∧ fastPackedPositive row word 103428 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103940 : fastPackedCompare row word 103940 512 false = true ∧ fastPackedPositive row word 103940 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104452 : fastPackedCompare row word 104452 512 false = true ∧ fastPackedPositive row word 104452 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
