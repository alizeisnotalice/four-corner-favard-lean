import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window104964 : fastPackedCompare row word 104964 512 false = true ∧ fastPackedPositive row word 104964 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105476 : fastPackedCompare row word 105476 512 false = true ∧ fastPackedPositive row word 105476 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105988 : fastPackedCompare row word 105988 512 false = true ∧ fastPackedPositive row word 105988 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window106500 : fastPackedCompare row word 106500 512 false = true ∧ fastPackedPositive row word 106500 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
