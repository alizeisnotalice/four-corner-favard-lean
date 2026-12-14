import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window110594 : fastPackedCompare row word 110594 512 true = true ∧ fastPackedPositive row word 110594 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111106 : fastPackedCompare row word 111106 512 true = true ∧ fastPackedPositive row word 111106 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111618 : fastPackedCompare row word 111618 512 true = true ∧ fastPackedPositive row word 111618 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112130 : fastPackedCompare row word 112130 512 true = true ∧ fastPackedPositive row word 112130 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
