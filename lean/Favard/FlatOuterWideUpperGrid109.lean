import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window183310 : fastPackedCompare row word 183310 512 true = true ∧ fastPackedPositive row word 183310 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183822 : fastPackedCompare row word 183822 512 true = true ∧ fastPackedPositive row word 183822 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184334 : fastPackedCompare row word 184334 512 true = true ∧ fastPackedPositive row word 184334 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184846 : fastPackedCompare row word 184846 512 true = true ∧ fastPackedPositive row word 184846 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
