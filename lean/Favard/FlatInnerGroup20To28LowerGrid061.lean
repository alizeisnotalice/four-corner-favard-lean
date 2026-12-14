import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window112135 : fastPackedCompare row word 112135 512 false = true ∧ fastPackedPositive row word 112135 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112647 : fastPackedCompare row word 112647 512 false = true ∧ fastPackedPositive row word 112647 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113159 : fastPackedCompare row word 113159 512 false = true ∧ fastPackedPositive row word 113159 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113671 : fastPackedCompare row word 113671 512 false = true ∧ fastPackedPositive row word 113671 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
