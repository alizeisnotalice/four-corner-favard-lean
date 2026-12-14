import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window189444 : fastPackedCompare row word 189444 512 true = true ∧ fastPackedPositive row word 189444 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window189956 : fastPackedCompare row word 189956 512 true = true ∧ fastPackedPositive row word 189956 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190468 : fastPackedCompare row word 190468 512 true = true ∧ fastPackedPositive row word 190468 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190980 : fastPackedCompare row word 190980 512 true = true ∧ fastPackedPositive row word 190980 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
