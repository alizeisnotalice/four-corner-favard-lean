import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window85510 : fastPackedCompare row word 85510 512 false = true ∧ fastPackedPositive row word 85510 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86022 : fastPackedCompare row word 86022 512 false = true ∧ fastPackedPositive row word 86022 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86534 : fastPackedCompare row word 86534 512 false = true ∧ fastPackedPositive row word 86534 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87046 : fastPackedCompare row word 87046 512 false = true ∧ fastPackedPositive row word 87046 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
