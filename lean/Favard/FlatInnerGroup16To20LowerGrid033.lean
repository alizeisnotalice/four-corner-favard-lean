import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window64517 : fastPackedCompare row word 64517 512 false = true ∧ fastPackedPositive row word 64517 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65029 : fastPackedCompare row word 65029 497 false = true ∧ fastPackedPositive row word 65029 497 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65526 : fastPackedCompare row word 65526 1 false = true ∧ fastPackedPositive row word 65526 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65527 : fastPackedCompare row word 65527 1 false = true ∧ fastPackedPositive row word 65527 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
