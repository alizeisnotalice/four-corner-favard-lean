import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window7174 : fastPackedCompare row word 7174 512 false = true ∧ fastPackedPositive row word 7174 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7686 : fastPackedCompare row word 7686 512 false = true ∧ fastPackedPositive row word 7686 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8198 : fastPackedCompare row word 8198 512 false = true ∧ fastPackedPositive row word 8198 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8710 : fastPackedCompare row word 8710 512 false = true ∧ fastPackedPositive row word 8710 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
