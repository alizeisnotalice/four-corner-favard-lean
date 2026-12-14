import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window62979 : fastPackedCompare row word 62979 512 false = true ∧ fastPackedPositive row word 62979 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63491 : fastPackedCompare row word 63491 512 false = true ∧ fastPackedPositive row word 63491 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64003 : fastPackedCompare row word 64003 512 false = true ∧ fastPackedPositive row word 64003 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64515 : fastPackedCompare row word 64515 512 false = true ∧ fastPackedPositive row word 64515 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
