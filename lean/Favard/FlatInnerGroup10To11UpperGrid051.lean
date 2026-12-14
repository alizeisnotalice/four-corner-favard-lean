import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window98307 : fastPackedCompare row word 98307 512 true = true ∧ fastPackedPositive row word 98307 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98819 : fastPackedCompare row word 98819 512 true = true ∧ fastPackedPositive row word 98819 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99331 : fastPackedCompare row word 99331 512 true = true ∧ fastPackedPositive row word 99331 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99843 : fastPackedCompare row word 99843 512 true = true ∧ fastPackedPositive row word 99843 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
