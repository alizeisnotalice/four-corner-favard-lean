import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window38403 : fastPackedCompare row word 38403 512 true = true ∧ fastPackedPositive row word 38403 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38915 : fastPackedCompare row word 38915 512 true = true ∧ fastPackedPositive row word 38915 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window39427 : fastPackedCompare row word 39427 512 true = true ∧ fastPackedPositive row word 39427 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window39939 : fastPackedCompare row word 39939 512 true = true ∧ fastPackedPositive row word 39939 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
