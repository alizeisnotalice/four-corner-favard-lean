import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window65524 : fastPackedCompare row word 65524 1 false = true ∧ fastPackedPositive row word 65524 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65525 : fastPackedCompare row word 65525 1 false = true ∧ fastPackedPositive row word 65525 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65526 : fastPackedCompare row word 65526 10 false = true ∧ fastPackedPositive row word 65526 10 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 10 false = true ∧ fastPackedPositive row word 65536 10 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
