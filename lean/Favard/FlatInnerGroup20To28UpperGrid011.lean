import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window19982 : fastPackedCompare row word 19982 512 true = true ∧ fastPackedPositive row word 19982 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20494 : fastPackedCompare row word 20494 512 true = true ∧ fastPackedPositive row word 20494 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21006 : fastPackedCompare row word 21006 512 true = true ∧ fastPackedPositive row word 21006 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21518 : fastPackedCompare row word 21518 512 true = true ∧ fastPackedPositive row word 21518 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
