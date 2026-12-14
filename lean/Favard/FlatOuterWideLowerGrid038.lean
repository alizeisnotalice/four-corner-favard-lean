import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window64526 : fastPackedCompare row word 64526 512 false = true ∧ fastPackedPositive row word 64526 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65038 : fastPackedCompare row word 65038 470 false = true ∧ fastPackedPositive row word 65038 470 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65508 : fastPackedCompare row word 65508 1 false = true ∧ fastPackedPositive row word 65508 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65509 : fastPackedCompare row word 65509 1 false = true ∧ fastPackedPositive row word 65509 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
