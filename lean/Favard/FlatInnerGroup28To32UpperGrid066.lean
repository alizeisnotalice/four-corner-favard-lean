import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window127496 : fastPackedCompare row word 127496 512 true = true ∧ fastPackedPositive row word 127496 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128008 : fastPackedCompare row word 128008 512 true = true ∧ fastPackedPositive row word 128008 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128520 : fastPackedCompare row word 128520 512 true = true ∧ fastPackedPositive row word 128520 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129032 : fastPackedCompare row word 129032 512 true = true ∧ fastPackedPositive row word 129032 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
