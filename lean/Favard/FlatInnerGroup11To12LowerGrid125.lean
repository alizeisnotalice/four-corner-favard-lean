import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window248320 : fastPackedCompare row word 248320 512 false = true ∧ fastPackedPositive row word 248320 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window248832 : fastPackedCompare row word 248832 512 false = true ∧ fastPackedPositive row word 248832 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window249344 : fastPackedCompare row word 249344 512 false = true ∧ fastPackedPositive row word 249344 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window249856 : fastPackedCompare row word 249856 512 false = true ∧ fastPackedPositive row word 249856 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
