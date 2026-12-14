import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window142848 : fastPackedCompare row word 142848 512 false = true ∧ fastPackedPositive row word 142848 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window143360 : fastPackedCompare row word 143360 512 false = true ∧ fastPackedPositive row word 143360 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window143872 : fastPackedCompare row word 143872 512 false = true ∧ fastPackedPositive row word 143872 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window144384 : fastPackedCompare row word 144384 512 false = true ∧ fastPackedPositive row word 144384 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
