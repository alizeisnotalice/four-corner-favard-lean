import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window118786 : fastPackedCompare row word 118786 512 false = true ∧ fastPackedPositive row word 118786 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window119298 : fastPackedCompare row word 119298 512 false = true ∧ fastPackedPositive row word 119298 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window119810 : fastPackedCompare row word 119810 512 false = true ∧ fastPackedPositive row word 119810 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120322 : fastPackedCompare row word 120322 512 false = true ∧ fastPackedPositive row word 120322 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
