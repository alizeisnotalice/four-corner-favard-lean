import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window191492 : fastPackedCompare row word 191492 512 false = true ∧ fastPackedPositive row word 191492 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192004 : fastPackedCompare row word 192004 512 false = true ∧ fastPackedPositive row word 192004 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192516 : fastPackedCompare row word 192516 512 false = true ∧ fastPackedPositive row word 192516 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window193028 : fastPackedCompare row word 193028 512 false = true ∧ fastPackedPositive row word 193028 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
