import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window32764 : fastPackedCompare row word 32764 8 true = true ∧ fastPackedPositive row word 32764 8 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32772 : fastPackedCompare row word 32772 1 true = true ∧ fastPackedPositive row word 32772 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32773 : fastPackedCompare row word 32773 512 true = true ∧ fastPackedPositive row word 32773 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33285 : fastPackedCompare row word 33285 512 true = true ∧ fastPackedPositive row word 33285 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
