import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window93702 : fastPackedCompare row word 93702 512 true = true ∧ fastPackedPositive row word 93702 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94214 : fastPackedCompare row word 94214 512 true = true ∧ fastPackedPositive row word 94214 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94726 : fastPackedCompare row word 94726 512 true = true ∧ fastPackedPositive row word 94726 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95238 : fastPackedCompare row word 95238 512 true = true ∧ fastPackedPositive row word 95238 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
