import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window31747 : fastPackedCompare row word 31747 512 true = true ∧ fastPackedPositive row word 31747 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32259 : fastPackedCompare row word 32259 507 true = true ∧ fastPackedPositive row word 32259 507 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32766 : fastPackedCompare row word 32766 1 true = true ∧ fastPackedPositive row word 32766 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32767 : fastPackedCompare row word 32767 2 true = true ∧ fastPackedPositive row word 32767 2 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
