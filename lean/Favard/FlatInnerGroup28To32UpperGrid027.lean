import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window52232 : fastPackedCompare row word 52232 512 true = true ∧ fastPackedPositive row word 52232 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52744 : fastPackedCompare row word 52744 512 true = true ∧ fastPackedPositive row word 52744 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53256 : fastPackedCompare row word 53256 512 true = true ∧ fastPackedPositive row word 53256 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53768 : fastPackedCompare row word 53768 512 true = true ∧ fastPackedPositive row word 53768 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
