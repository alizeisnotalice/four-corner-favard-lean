import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window159232 : fastPackedCompare row word 159232 512 false = true ∧ fastPackedPositive row word 159232 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window159744 : fastPackedCompare row word 159744 512 false = true ∧ fastPackedPositive row word 159744 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window160256 : fastPackedCompare row word 160256 512 false = true ∧ fastPackedPositive row word 160256 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window160768 : fastPackedCompare row word 160768 512 false = true ∧ fastPackedPositive row word 160768 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
