import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window83978 : fastPackedCompare row word 83978 512 true = true ∧ fastPackedPositive row word 83978 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84490 : fastPackedCompare row word 84490 512 true = true ∧ fastPackedPositive row word 84490 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85002 : fastPackedCompare row word 85002 512 true = true ∧ fastPackedPositive row word 85002 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85514 : fastPackedCompare row word 85514 512 true = true ∧ fastPackedPositive row word 85514 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
