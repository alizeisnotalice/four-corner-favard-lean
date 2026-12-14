import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window86026 : fastPackedCompare row word 86026 512 true = true ∧ fastPackedPositive row word 86026 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86538 : fastPackedCompare row word 86538 512 true = true ∧ fastPackedPositive row word 86538 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87050 : fastPackedCompare row word 87050 512 true = true ∧ fastPackedPositive row word 87050 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87562 : fastPackedCompare row word 87562 512 true = true ∧ fastPackedPositive row word 87562 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
