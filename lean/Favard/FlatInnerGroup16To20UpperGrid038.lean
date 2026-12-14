import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window71690 : fastPackedCompare row word 71690 512 true = true ∧ fastPackedPositive row word 71690 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72202 : fastPackedCompare row word 72202 512 true = true ∧ fastPackedPositive row word 72202 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72714 : fastPackedCompare row word 72714 512 true = true ∧ fastPackedPositive row word 72714 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73226 : fastPackedCompare row word 73226 512 true = true ∧ fastPackedPositive row word 73226 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
