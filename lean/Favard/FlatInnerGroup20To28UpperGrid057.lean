import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window103943 : fastPackedCompare row word 103943 512 true = true ∧ fastPackedPositive row word 103943 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104455 : fastPackedCompare row word 104455 512 true = true ∧ fastPackedPositive row word 104455 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104967 : fastPackedCompare row word 104967 512 true = true ∧ fastPackedPositive row word 104967 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105479 : fastPackedCompare row word 105479 512 true = true ∧ fastPackedPositive row word 105479 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
