import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window193543 : fastPackedCompare row word 193543 512 false = true ∧ fastPackedPositive row word 193543 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194055 : fastPackedCompare row word 194055 512 false = true ∧ fastPackedPositive row word 194055 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194567 : fastPackedCompare row word 194567 512 false = true ∧ fastPackedPositive row word 194567 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195079 : fastPackedCompare row word 195079 512 false = true ∧ fastPackedPositive row word 195079 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
