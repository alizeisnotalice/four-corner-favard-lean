import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window256512 : fastPackedCompare row word 256512 512 false = true ∧ fastPackedPositive row word 256512 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window257024 : fastPackedCompare row word 257024 512 false = true ∧ fastPackedPositive row word 257024 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window257536 : fastPackedCompare row word 257536 512 false = true ∧ fastPackedPositive row word 257536 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window258048 : fastPackedCompare row word 258048 512 false = true ∧ fastPackedPositive row word 258048 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
