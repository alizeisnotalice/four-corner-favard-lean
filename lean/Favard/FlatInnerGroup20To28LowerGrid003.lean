import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window3598 : fastPackedCompare row word 3598 512 false = true ∧ fastPackedPositive row word 3598 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4110 : fastPackedCompare row word 4110 512 false = true ∧ fastPackedPositive row word 4110 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4622 : fastPackedCompare row word 4622 512 false = true ∧ fastPackedPositive row word 4622 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5134 : fastPackedCompare row word 5134 512 false = true ∧ fastPackedPositive row word 5134 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
