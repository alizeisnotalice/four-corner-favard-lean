import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window36355 : fastPackedCompare row word 36355 512 true = true ∧ fastPackedPositive row word 36355 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36867 : fastPackedCompare row word 36867 512 true = true ∧ fastPackedPositive row word 36867 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37379 : fastPackedCompare row word 37379 512 true = true ∧ fastPackedPositive row word 37379 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37891 : fastPackedCompare row word 37891 512 true = true ∧ fastPackedPositive row word 37891 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
