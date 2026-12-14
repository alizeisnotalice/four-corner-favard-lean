import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window120327 : fastPackedCompare row word 120327 512 false = true ∧ fastPackedPositive row word 120327 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120839 : fastPackedCompare row word 120839 512 false = true ∧ fastPackedPositive row word 120839 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121351 : fastPackedCompare row word 121351 512 false = true ∧ fastPackedPositive row word 121351 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121863 : fastPackedCompare row word 121863 512 false = true ∧ fastPackedPositive row word 121863 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
