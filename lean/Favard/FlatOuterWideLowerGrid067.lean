import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window103950 : fastPackedCompare row word 103950 512 false = true ∧ fastPackedPositive row word 103950 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104462 : fastPackedCompare row word 104462 512 false = true ∧ fastPackedPositive row word 104462 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104974 : fastPackedCompare row word 104974 512 false = true ∧ fastPackedPositive row word 104974 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105486 : fastPackedCompare row word 105486 512 false = true ∧ fastPackedPositive row word 105486 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
