import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window50190 : fastPackedCompare row word 50190 512 false = true ∧ fastPackedPositive row word 50190 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50702 : fastPackedCompare row word 50702 512 false = true ∧ fastPackedPositive row word 50702 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51214 : fastPackedCompare row word 51214 512 false = true ∧ fastPackedPositive row word 51214 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51726 : fastPackedCompare row word 51726 512 false = true ∧ fastPackedPositive row word 51726 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
