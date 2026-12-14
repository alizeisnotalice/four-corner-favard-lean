import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window229888 : fastPackedCompare row word 229888 512 true = true ∧ fastPackedPositive row word 229888 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window230400 : fastPackedCompare row word 230400 512 true = true ∧ fastPackedPositive row word 230400 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window230912 : fastPackedCompare row word 230912 512 true = true ∧ fastPackedPositive row word 230912 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window231424 : fastPackedCompare row word 231424 512 true = true ∧ fastPackedPositive row word 231424 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
