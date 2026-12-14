import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window109060 : fastPackedCompare row word 109060 512 false = true ∧ fastPackedPositive row word 109060 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109572 : fastPackedCompare row word 109572 512 false = true ∧ fastPackedPositive row word 109572 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110084 : fastPackedCompare row word 110084 512 false = true ∧ fastPackedPositive row word 110084 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110596 : fastPackedCompare row word 110596 512 false = true ∧ fastPackedPositive row word 110596 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
