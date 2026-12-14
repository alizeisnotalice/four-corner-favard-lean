import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window134656 : fastPackedCompare row word 134656 512 false = true ∧ fastPackedPositive row word 134656 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window135168 : fastPackedCompare row word 135168 512 false = true ∧ fastPackedPositive row word 135168 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window135680 : fastPackedCompare row word 135680 512 false = true ∧ fastPackedPositive row word 135680 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window136192 : fastPackedCompare row word 136192 512 false = true ∧ fastPackedPositive row word 136192 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
