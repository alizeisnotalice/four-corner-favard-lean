import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window189447 : fastPackedCompare row word 189447 512 true = true ∧ fastPackedPositive row word 189447 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window189959 : fastPackedCompare row word 189959 512 true = true ∧ fastPackedPositive row word 189959 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190471 : fastPackedCompare row word 190471 512 true = true ∧ fastPackedPositive row word 190471 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190983 : fastPackedCompare row word 190983 512 true = true ∧ fastPackedPositive row word 190983 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
