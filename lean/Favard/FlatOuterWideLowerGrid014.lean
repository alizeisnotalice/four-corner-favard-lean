import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window22044 : fastPackedCompare row word 22044 512 false = true ∧ fastPackedPositive row word 22044 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22556 : fastPackedCompare row word 22556 512 false = true ∧ fastPackedPositive row word 22556 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23068 : fastPackedCompare row word 23068 512 false = true ∧ fastPackedPositive row word 23068 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23580 : fastPackedCompare row word 23580 512 false = true ∧ fastPackedPositive row word 23580 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
