import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window62478 : fastPackedCompare row word 62478 512 false = true ∧ fastPackedPositive row word 62478 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62990 : fastPackedCompare row word 62990 512 false = true ∧ fastPackedPositive row word 62990 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63502 : fastPackedCompare row word 63502 512 false = true ∧ fastPackedPositive row word 63502 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64014 : fastPackedCompare row word 64014 512 false = true ∧ fastPackedPositive row word 64014 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
