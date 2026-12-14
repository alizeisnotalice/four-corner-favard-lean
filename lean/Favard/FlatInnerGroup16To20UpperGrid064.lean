import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window123397 : fastPackedCompare row word 123397 512 true = true ∧ fastPackedPositive row word 123397 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123909 : fastPackedCompare row word 123909 512 true = true ∧ fastPackedPositive row word 123909 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124421 : fastPackedCompare row word 124421 512 true = true ∧ fastPackedPositive row word 124421 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124933 : fastPackedCompare row word 124933 512 true = true ∧ fastPackedPositive row word 124933 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
