import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window81928 : fastPackedCompare row word 81928 512 false = true ∧ fastPackedPositive row word 81928 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82440 : fastPackedCompare row word 82440 512 false = true ∧ fastPackedPositive row word 82440 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82952 : fastPackedCompare row word 82952 512 false = true ∧ fastPackedPositive row word 82952 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83464 : fastPackedCompare row word 83464 512 false = true ∧ fastPackedPositive row word 83464 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
