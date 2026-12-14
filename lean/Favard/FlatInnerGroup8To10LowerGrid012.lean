import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window23557 : fastPackedCompare row word 23557 512 false = true ∧ fastPackedPositive row word 23557 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24069 : fastPackedCompare row word 24069 512 false = true ∧ fastPackedPositive row word 24069 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24581 : fastPackedCompare row word 24581 512 false = true ∧ fastPackedPositive row word 24581 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25093 : fastPackedCompare row word 25093 512 false = true ∧ fastPackedPositive row word 25093 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
