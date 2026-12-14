import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window195589 : fastPackedCompare row word 195589 512 false = true ∧ fastPackedPositive row word 195589 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196101 : fastPackedCompare row word 196101 507 false = true ∧ fastPackedPositive row word 196101 507 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 false = true ∧ fastPackedPositive row word 196608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window197120 : fastPackedCompare row word 197120 512 false = true ∧ fastPackedPositive row word 197120 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
