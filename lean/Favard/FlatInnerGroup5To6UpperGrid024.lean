import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window46594 : fastPackedCompare row word 46594 512 true = true ∧ fastPackedPositive row word 46594 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47106 : fastPackedCompare row word 47106 512 true = true ∧ fastPackedPositive row word 47106 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47618 : fastPackedCompare row word 47618 512 true = true ∧ fastPackedPositive row word 47618 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window48130 : fastPackedCompare row word 48130 512 true = true ∧ fastPackedPositive row word 48130 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
