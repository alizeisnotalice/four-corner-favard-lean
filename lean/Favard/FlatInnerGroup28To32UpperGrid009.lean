import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window16912 : fastPackedCompare row word 16912 512 true = true ∧ fastPackedPositive row word 16912 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17424 : fastPackedCompare row word 17424 512 true = true ∧ fastPackedPositive row word 17424 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17936 : fastPackedCompare row word 17936 512 true = true ∧ fastPackedPositive row word 17936 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18448 : fastPackedCompare row word 18448 512 true = true ∧ fastPackedPositive row word 18448 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
