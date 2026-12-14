import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window31240 : fastPackedCompare row word 31240 512 true = true ∧ fastPackedPositive row word 31240 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31752 : fastPackedCompare row word 31752 512 true = true ∧ fastPackedPositive row word 31752 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32264 : fastPackedCompare row word 32264 500 true = true ∧ fastPackedPositive row word 32264 500 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32764 : fastPackedCompare row word 32764 1 true = true ∧ fastPackedPositive row word 32764 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
