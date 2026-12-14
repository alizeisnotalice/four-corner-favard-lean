import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window86030 : fastPackedCompare row word 86030 512 false = true ∧ fastPackedPositive row word 86030 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86542 : fastPackedCompare row word 86542 512 false = true ∧ fastPackedPositive row word 86542 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87054 : fastPackedCompare row word 87054 512 false = true ∧ fastPackedPositive row word 87054 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87566 : fastPackedCompare row word 87566 512 false = true ∧ fastPackedPositive row word 87566 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
