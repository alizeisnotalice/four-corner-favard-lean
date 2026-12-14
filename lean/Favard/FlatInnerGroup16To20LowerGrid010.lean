import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window18954 : fastPackedCompare row word 18954 512 false = true ∧ fastPackedPositive row word 18954 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19466 : fastPackedCompare row word 19466 512 false = true ∧ fastPackedPositive row word 19466 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19978 : fastPackedCompare row word 19978 512 false = true ∧ fastPackedPositive row word 19978 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20490 : fastPackedCompare row word 20490 512 false = true ∧ fastPackedPositive row word 20490 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
