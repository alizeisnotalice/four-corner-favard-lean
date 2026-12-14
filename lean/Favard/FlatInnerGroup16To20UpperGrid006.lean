import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window10762 : fastPackedCompare row word 10762 512 true = true ∧ fastPackedPositive row word 10762 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11274 : fastPackedCompare row word 11274 512 true = true ∧ fastPackedPositive row word 11274 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11786 : fastPackedCompare row word 11786 512 true = true ∧ fastPackedPositive row word 11786 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12298 : fastPackedCompare row word 12298 512 true = true ∧ fastPackedPositive row word 12298 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
