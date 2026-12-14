import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window157184 : fastPackedCompare row word 157184 512 false = true ∧ fastPackedPositive row word 157184 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window157696 : fastPackedCompare row word 157696 512 false = true ∧ fastPackedPositive row word 157696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window158208 : fastPackedCompare row word 158208 512 false = true ∧ fastPackedPositive row word 158208 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window158720 : fastPackedCompare row word 158720 512 false = true ∧ fastPackedPositive row word 158720 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
