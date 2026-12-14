import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window187397 : fastPackedCompare row word 187397 512 false = true ∧ fastPackedPositive row word 187397 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187909 : fastPackedCompare row word 187909 512 false = true ∧ fastPackedPositive row word 187909 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188421 : fastPackedCompare row word 188421 512 false = true ∧ fastPackedPositive row word 188421 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188933 : fastPackedCompare row word 188933 512 false = true ∧ fastPackedPositive row word 188933 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
