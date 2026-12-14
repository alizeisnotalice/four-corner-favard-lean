import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window163829 : fastPackedCompare row word 163829 1 false = true ∧ fastPackedPositive row word 163829 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163830 : fastPackedCompare row word 163830 1 false = true ∧ fastPackedPositive row word 163830 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163831 : fastPackedCompare row word 163831 1 false = true ∧ fastPackedPositive row word 163831 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163832 : fastPackedCompare row word 163832 16 false = true ∧ fastPackedPositive row word 163832 16 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
