import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window166403 : fastPackedCompare row word 166403 512 true = true ∧ fastPackedPositive row word 166403 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166915 : fastPackedCompare row word 166915 512 true = true ∧ fastPackedPositive row word 166915 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167427 : fastPackedCompare row word 167427 512 true = true ∧ fastPackedPositive row word 167427 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167939 : fastPackedCompare row word 167939 512 true = true ∧ fastPackedPositive row word 167939 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
