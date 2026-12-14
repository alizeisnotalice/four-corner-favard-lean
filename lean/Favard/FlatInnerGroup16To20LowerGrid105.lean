import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window205824 : fastPackedCompare row word 205824 512 false = true ∧ fastPackedPositive row word 205824 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window206336 : fastPackedCompare row word 206336 512 false = true ∧ fastPackedPositive row word 206336 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window206848 : fastPackedCompare row word 206848 512 false = true ∧ fastPackedPositive row word 206848 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window207360 : fastPackedCompare row word 207360 512 false = true ∧ fastPackedPositive row word 207360 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
