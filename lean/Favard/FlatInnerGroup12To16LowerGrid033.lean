import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window64516 : fastPackedCompare row word 64516 512 false = true ∧ fastPackedPositive row word 64516 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65028 : fastPackedCompare row word 65028 500 false = true ∧ fastPackedPositive row word 65028 500 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65528 : fastPackedCompare row word 65528 1 false = true ∧ fastPackedPositive row word 65528 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65529 : fastPackedCompare row word 65529 1 false = true ∧ fastPackedPositive row word 65529 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
