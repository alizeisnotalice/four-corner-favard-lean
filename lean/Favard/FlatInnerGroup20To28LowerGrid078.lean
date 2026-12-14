import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window146944 : fastPackedCompare row word 146944 512 false = true ∧ fastPackedPositive row word 146944 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window147456 : fastPackedCompare row word 147456 512 false = true ∧ fastPackedPositive row word 147456 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window147968 : fastPackedCompare row word 147968 512 false = true ∧ fastPackedPositive row word 147968 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window148480 : fastPackedCompare row word 148480 512 false = true ∧ fastPackedPositive row word 148480 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
