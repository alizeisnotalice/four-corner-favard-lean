import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window94216 : fastPackedCompare row word 94216 512 true = true ∧ fastPackedPositive row word 94216 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94728 : fastPackedCompare row word 94728 512 true = true ∧ fastPackedPositive row word 94728 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95240 : fastPackedCompare row word 95240 512 true = true ∧ fastPackedPositive row word 95240 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95752 : fastPackedCompare row word 95752 512 true = true ∧ fastPackedPositive row word 95752 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
