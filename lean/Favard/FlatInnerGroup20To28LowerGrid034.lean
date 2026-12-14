import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window64519 : fastPackedCompare row word 64519 512 false = true ∧ fastPackedPositive row word 64519 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65031 : fastPackedCompare row word 65031 491 false = true ∧ fastPackedPositive row word 65031 491 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65522 : fastPackedCompare row word 65522 1 false = true ∧ fastPackedPositive row word 65522 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65523 : fastPackedCompare row word 65523 1 false = true ∧ fastPackedPositive row word 65523 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
