import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window10768 : fastPackedCompare row word 10768 512 true = true ∧ fastPackedPositive row word 10768 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11280 : fastPackedCompare row word 11280 512 true = true ∧ fastPackedPositive row word 11280 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11792 : fastPackedCompare row word 11792 512 true = true ∧ fastPackedPositive row word 11792 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12304 : fastPackedCompare row word 12304 512 true = true ∧ fastPackedPositive row word 12304 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
