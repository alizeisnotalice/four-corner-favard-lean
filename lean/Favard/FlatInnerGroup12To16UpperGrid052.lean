import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window98820 : fastPackedCompare row word 98820 512 true = true ∧ fastPackedPositive row word 98820 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99332 : fastPackedCompare row word 99332 512 true = true ∧ fastPackedPositive row word 99332 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99844 : fastPackedCompare row word 99844 512 true = true ∧ fastPackedPositive row word 99844 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100356 : fastPackedCompare row word 100356 512 true = true ∧ fastPackedPositive row word 100356 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
