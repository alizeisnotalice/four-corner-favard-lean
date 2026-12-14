import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window11790 : fastPackedCompare row word 11790 512 true = true ∧ fastPackedPositive row word 11790 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12302 : fastPackedCompare row word 12302 512 true = true ∧ fastPackedPositive row word 12302 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12814 : fastPackedCompare row word 12814 512 true = true ∧ fastPackedPositive row word 12814 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13326 : fastPackedCompare row word 13326 512 true = true ∧ fastPackedPositive row word 13326 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
