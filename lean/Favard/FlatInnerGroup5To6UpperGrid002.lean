import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window3075 : fastPackedCompare row word 3075 512 true = true ∧ fastPackedPositive row word 3075 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3587 : fastPackedCompare row word 3587 512 true = true ∧ fastPackedPositive row word 3587 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4099 : fastPackedCompare row word 4099 512 true = true ∧ fastPackedPositive row word 4099 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4611 : fastPackedCompare row word 4611 512 true = true ∧ fastPackedPositive row word 4611 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
