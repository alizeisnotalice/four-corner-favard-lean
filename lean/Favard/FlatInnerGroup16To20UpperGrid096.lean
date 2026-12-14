import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window187397 : fastPackedCompare row word 187397 512 true = true ∧ fastPackedPositive row word 187397 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187909 : fastPackedCompare row word 187909 512 true = true ∧ fastPackedPositive row word 187909 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188421 : fastPackedCompare row word 188421 512 true = true ∧ fastPackedPositive row word 188421 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188933 : fastPackedCompare row word 188933 512 true = true ∧ fastPackedPositive row word 188933 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
