import Favard.FlatInnerGroup8To10Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Upper
open FlatLanes

theorem window17413 : fastPackedCompare row word 17413 512 true = true ∧ fastPackedPositive row word 17413 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17925 : fastPackedCompare row word 17925 512 true = true ∧ fastPackedPositive row word 17925 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18437 : fastPackedCompare row word 18437 512 true = true ∧ fastPackedPositive row word 18437 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18949 : fastPackedCompare row word 18949 512 true = true ∧ fastPackedPositive row word 18949 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Upper
