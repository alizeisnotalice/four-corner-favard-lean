import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window203264 : fastPackedCompare row word 203264 512 false = true ∧ fastPackedPositive row word 203264 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window203776 : fastPackedCompare row word 203776 512 false = true ∧ fastPackedPositive row word 203776 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window204288 : fastPackedCompare row word 204288 512 false = true ∧ fastPackedPositive row word 204288 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window204800 : fastPackedCompare row word 204800 512 false = true ∧ fastPackedPositive row word 204800 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
