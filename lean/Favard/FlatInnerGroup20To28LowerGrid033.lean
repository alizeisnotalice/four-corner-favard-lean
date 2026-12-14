import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window62471 : fastPackedCompare row word 62471 512 false = true ∧ fastPackedPositive row word 62471 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62983 : fastPackedCompare row word 62983 512 false = true ∧ fastPackedPositive row word 62983 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63495 : fastPackedCompare row word 63495 512 false = true ∧ fastPackedPositive row word 63495 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64007 : fastPackedCompare row word 64007 512 false = true ∧ fastPackedPositive row word 64007 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
