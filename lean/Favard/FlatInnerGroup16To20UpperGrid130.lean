import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window257024 : fastPackedCompare row word 257024 512 true = true ∧ fastPackedPositive row word 257024 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window257536 : fastPackedCompare row word 257536 512 true = true ∧ fastPackedPositive row word 257536 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window258048 : fastPackedCompare row word 258048 512 true = true ∧ fastPackedPositive row word 258048 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window258560 : fastPackedCompare row word 258560 512 true = true ∧ fastPackedPositive row word 258560 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
