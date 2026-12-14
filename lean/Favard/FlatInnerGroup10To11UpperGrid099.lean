import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window195075 : fastPackedCompare row word 195075 512 true = true ∧ fastPackedPositive row word 195075 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195587 : fastPackedCompare row word 195587 512 true = true ∧ fastPackedPositive row word 195587 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196099 : fastPackedCompare row word 196099 509 true = true ∧ fastPackedPositive row word 196099 509 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 true = true ∧ fastPackedPositive row word 196608 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
