import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window60424 : fastPackedCompare row word 60424 512 true = true ∧ fastPackedPositive row word 60424 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window60936 : fastPackedCompare row word 60936 512 true = true ∧ fastPackedPositive row word 60936 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61448 : fastPackedCompare row word 61448 512 true = true ∧ fastPackedPositive row word 61448 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61960 : fastPackedCompare row word 61960 512 true = true ∧ fastPackedPositive row word 61960 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
