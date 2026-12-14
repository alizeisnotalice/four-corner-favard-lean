import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window124423 : fastPackedCompare row word 124423 512 true = true ∧ fastPackedPositive row word 124423 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124935 : fastPackedCompare row word 124935 512 true = true ∧ fastPackedPositive row word 124935 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125447 : fastPackedCompare row word 125447 512 true = true ∧ fastPackedPositive row word 125447 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125959 : fastPackedCompare row word 125959 512 true = true ∧ fastPackedPositive row word 125959 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
