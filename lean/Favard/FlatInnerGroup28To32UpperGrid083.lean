import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window162304 : fastPackedCompare row word 162304 512 true = true ∧ fastPackedPositive row word 162304 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window162816 : fastPackedCompare row word 162816 512 true = true ∧ fastPackedPositive row word 162816 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163328 : fastPackedCompare row word 163328 504 true = true ∧ fastPackedPositive row word 163328 504 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163832 : fastPackedCompare row word 163832 1 true = true ∧ fastPackedPositive row word 163832 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
