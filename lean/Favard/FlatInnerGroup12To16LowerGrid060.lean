import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window115204 : fastPackedCompare row word 115204 512 false = true ∧ fastPackedPositive row word 115204 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115716 : fastPackedCompare row word 115716 512 false = true ∧ fastPackedPositive row word 115716 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116228 : fastPackedCompare row word 116228 512 false = true ∧ fastPackedPositive row word 116228 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116740 : fastPackedCompare row word 116740 512 false = true ∧ fastPackedPositive row word 116740 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
