import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window143360 : fastPackedCompare row word 143360 512 false = true ∧ fastPackedPositive row word 143360 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window143872 : fastPackedCompare row word 143872 512 false = true ∧ fastPackedPositive row word 143872 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window144384 : fastPackedCompare row word 144384 512 false = true ∧ fastPackedPositive row word 144384 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window144896 : fastPackedCompare row word 144896 512 false = true ∧ fastPackedPositive row word 144896 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
