import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window34307 : fastPackedCompare row word 34307 512 false = true ∧ fastPackedPositive row word 34307 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34819 : fastPackedCompare row word 34819 512 false = true ∧ fastPackedPositive row word 34819 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window35331 : fastPackedCompare row word 35331 512 false = true ∧ fastPackedPositive row word 35331 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window35843 : fastPackedCompare row word 35843 512 false = true ∧ fastPackedPositive row word 35843 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
