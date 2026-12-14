import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window33797 : fastPackedCompare row word 33797 512 true = true ∧ fastPackedPositive row word 33797 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34309 : fastPackedCompare row word 34309 512 true = true ∧ fastPackedPositive row word 34309 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34821 : fastPackedCompare row word 34821 512 true = true ∧ fastPackedPositive row word 34821 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window35333 : fastPackedCompare row word 35333 512 true = true ∧ fastPackedPositive row word 35333 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
