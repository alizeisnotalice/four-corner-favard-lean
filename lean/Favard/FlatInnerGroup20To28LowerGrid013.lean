import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window24078 : fastPackedCompare row word 24078 512 false = true ∧ fastPackedPositive row word 24078 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24590 : fastPackedCompare row word 24590 512 false = true ∧ fastPackedPositive row word 24590 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25102 : fastPackedCompare row word 25102 512 false = true ∧ fastPackedPositive row word 25102 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25614 : fastPackedCompare row word 25614 512 false = true ∧ fastPackedPositive row word 25614 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
