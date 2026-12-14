import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window128526 : fastPackedCompare row word 128526 512 false = true ∧ fastPackedPositive row word 128526 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129038 : fastPackedCompare row word 129038 512 false = true ∧ fastPackedPositive row word 129038 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129550 : fastPackedCompare row word 129550 512 false = true ∧ fastPackedPositive row word 129550 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130062 : fastPackedCompare row word 130062 512 false = true ∧ fastPackedPositive row word 130062 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
