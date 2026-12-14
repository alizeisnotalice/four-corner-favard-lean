import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window62469 : fastPackedCompare row word 62469 512 true = true ∧ fastPackedPositive row word 62469 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62981 : fastPackedCompare row word 62981 512 true = true ∧ fastPackedPositive row word 62981 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63493 : fastPackedCompare row word 63493 512 true = true ∧ fastPackedPositive row word 63493 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64005 : fastPackedCompare row word 64005 512 true = true ∧ fastPackedPositive row word 64005 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
