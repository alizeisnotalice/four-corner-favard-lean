import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window111108 : fastPackedCompare row word 111108 512 true = true ∧ fastPackedPositive row word 111108 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111620 : fastPackedCompare row word 111620 512 true = true ∧ fastPackedPositive row word 111620 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112132 : fastPackedCompare row word 112132 512 true = true ∧ fastPackedPositive row word 112132 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112644 : fastPackedCompare row word 112644 512 true = true ∧ fastPackedPositive row word 112644 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
