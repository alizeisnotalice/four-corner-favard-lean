import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window52739 : fastPackedCompare row word 52739 512 false = true ∧ fastPackedPositive row word 52739 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53251 : fastPackedCompare row word 53251 512 false = true ∧ fastPackedPositive row word 53251 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53763 : fastPackedCompare row word 53763 512 false = true ∧ fastPackedPositive row word 53763 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54275 : fastPackedCompare row word 54275 512 false = true ∧ fastPackedPositive row word 54275 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
