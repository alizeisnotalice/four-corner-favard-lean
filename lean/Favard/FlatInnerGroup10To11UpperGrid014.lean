import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window27654 : fastPackedCompare row word 27654 512 true = true ∧ fastPackedPositive row word 27654 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28166 : fastPackedCompare row word 28166 512 true = true ∧ fastPackedPositive row word 28166 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28678 : fastPackedCompare row word 28678 512 true = true ∧ fastPackedPositive row word 28678 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29190 : fastPackedCompare row word 29190 512 true = true ∧ fastPackedPositive row word 29190 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
