import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window173060 : fastPackedCompare row word 173060 512 false = true ∧ fastPackedPositive row word 173060 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173572 : fastPackedCompare row word 173572 512 false = true ∧ fastPackedPositive row word 173572 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174084 : fastPackedCompare row word 174084 512 false = true ∧ fastPackedPositive row word 174084 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174596 : fastPackedCompare row word 174596 512 false = true ∧ fastPackedPositive row word 174596 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
