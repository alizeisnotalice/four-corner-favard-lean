import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window65546 : fastPackedCompare row word 65546 512 false = true ∧ fastPackedPositive row word 65546 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66058 : fastPackedCompare row word 66058 512 false = true ∧ fastPackedPositive row word 66058 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66570 : fastPackedCompare row word 66570 512 false = true ∧ fastPackedPositive row word 66570 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67082 : fastPackedCompare row word 67082 512 false = true ∧ fastPackedPositive row word 67082 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
