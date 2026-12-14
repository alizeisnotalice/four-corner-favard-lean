import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window33806 : fastPackedCompare row word 33806 512 false = true ∧ fastPackedPositive row word 33806 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34318 : fastPackedCompare row word 34318 512 false = true ∧ fastPackedPositive row word 34318 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34830 : fastPackedCompare row word 34830 512 false = true ∧ fastPackedPositive row word 34830 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window35342 : fastPackedCompare row word 35342 512 false = true ∧ fastPackedPositive row word 35342 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
