import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window246272 : fastPackedCompare row word 246272 512 false = true ∧ fastPackedPositive row word 246272 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window246784 : fastPackedCompare row word 246784 512 false = true ∧ fastPackedPositive row word 246784 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window247296 : fastPackedCompare row word 247296 512 false = true ∧ fastPackedPositive row word 247296 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window247808 : fastPackedCompare row word 247808 512 false = true ∧ fastPackedPositive row word 247808 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
