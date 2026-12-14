import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window168451 : fastPackedCompare row word 168451 512 false = true ∧ fastPackedPositive row word 168451 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168963 : fastPackedCompare row word 168963 512 false = true ∧ fastPackedPositive row word 168963 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169475 : fastPackedCompare row word 169475 512 false = true ∧ fastPackedPositive row word 169475 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169987 : fastPackedCompare row word 169987 512 false = true ∧ fastPackedPositive row word 169987 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
