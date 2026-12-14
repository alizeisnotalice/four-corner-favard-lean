import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window207872 : fastPackedCompare row word 207872 512 true = true ∧ fastPackedPositive row word 207872 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window208384 : fastPackedCompare row word 208384 512 true = true ∧ fastPackedPositive row word 208384 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window208896 : fastPackedCompare row word 208896 512 true = true ∧ fastPackedPositive row word 208896 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window209408 : fastPackedCompare row word 209408 512 true = true ∧ fastPackedPositive row word 209408 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
