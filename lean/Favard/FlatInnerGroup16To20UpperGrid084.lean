import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window163836 : fastPackedCompare row word 163836 8 true = true ∧ fastPackedPositive row word 163836 8 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163844 : fastPackedCompare row word 163844 1 true = true ∧ fastPackedPositive row word 163844 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163845 : fastPackedCompare row word 163845 512 true = true ∧ fastPackedPositive row word 163845 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window164357 : fastPackedCompare row word 164357 512 true = true ∧ fastPackedPositive row word 164357 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
