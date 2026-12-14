import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window35844 : fastPackedCompare row word 35844 512 true = true ∧ fastPackedPositive row word 35844 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36356 : fastPackedCompare row word 36356 512 true = true ∧ fastPackedPositive row word 36356 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36868 : fastPackedCompare row word 36868 512 true = true ∧ fastPackedPositive row word 36868 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37380 : fastPackedCompare row word 37380 512 true = true ∧ fastPackedPositive row word 37380 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
