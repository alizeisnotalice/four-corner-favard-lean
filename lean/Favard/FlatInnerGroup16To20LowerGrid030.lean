import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window58373 : fastPackedCompare row word 58373 512 false = true ∧ fastPackedPositive row word 58373 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window58885 : fastPackedCompare row word 58885 512 false = true ∧ fastPackedPositive row word 58885 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59397 : fastPackedCompare row word 59397 512 false = true ∧ fastPackedPositive row word 59397 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59909 : fastPackedCompare row word 59909 512 false = true ∧ fastPackedPositive row word 59909 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
