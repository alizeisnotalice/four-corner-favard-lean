import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window25104 : fastPackedCompare row word 25104 512 false = true ∧ fastPackedPositive row word 25104 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25616 : fastPackedCompare row word 25616 512 false = true ∧ fastPackedPositive row word 25616 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26128 : fastPackedCompare row word 26128 512 false = true ∧ fastPackedPositive row word 26128 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26640 : fastPackedCompare row word 26640 512 false = true ∧ fastPackedPositive row word 26640 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
