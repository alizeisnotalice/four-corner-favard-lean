import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window224256 : fastPackedCompare row word 224256 512 true = true ∧ fastPackedPositive row word 224256 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window224768 : fastPackedCompare row word 224768 512 true = true ∧ fastPackedPositive row word 224768 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window225280 : fastPackedCompare row word 225280 512 true = true ∧ fastPackedPositive row word 225280 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window225792 : fastPackedCompare row word 225792 512 true = true ∧ fastPackedPositive row word 225792 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
