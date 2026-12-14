import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window126478 : fastPackedCompare row word 126478 512 false = true ∧ fastPackedPositive row word 126478 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126990 : fastPackedCompare row word 126990 512 false = true ∧ fastPackedPositive row word 126990 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window127502 : fastPackedCompare row word 127502 512 false = true ∧ fastPackedPositive row word 127502 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128014 : fastPackedCompare row word 128014 512 false = true ∧ fastPackedPositive row word 128014 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
