import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window52238 : fastPackedCompare row word 52238 512 false = true ∧ fastPackedPositive row word 52238 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52750 : fastPackedCompare row word 52750 512 false = true ∧ fastPackedPositive row word 52750 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53262 : fastPackedCompare row word 53262 512 false = true ∧ fastPackedPositive row word 53262 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53774 : fastPackedCompare row word 53774 512 false = true ∧ fastPackedPositive row word 53774 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
