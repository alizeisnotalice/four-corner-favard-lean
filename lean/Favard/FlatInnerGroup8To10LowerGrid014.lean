import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window27653 : fastPackedCompare row word 27653 512 false = true ∧ fastPackedPositive row word 27653 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28165 : fastPackedCompare row word 28165 512 false = true ∧ fastPackedPositive row word 28165 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28677 : fastPackedCompare row word 28677 512 false = true ∧ fastPackedPositive row word 28677 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29189 : fastPackedCompare row word 29189 512 false = true ∧ fastPackedPositive row word 29189 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
