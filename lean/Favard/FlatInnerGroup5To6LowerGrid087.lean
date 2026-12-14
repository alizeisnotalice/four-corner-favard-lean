import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window170498 : fastPackedCompare row word 170498 512 false = true ∧ fastPackedPositive row word 170498 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171010 : fastPackedCompare row word 171010 512 false = true ∧ fastPackedPositive row word 171010 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171522 : fastPackedCompare row word 171522 512 false = true ∧ fastPackedPositive row word 171522 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172034 : fastPackedCompare row word 172034 512 false = true ∧ fastPackedPositive row word 172034 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
