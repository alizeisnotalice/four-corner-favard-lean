import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window190979 : fastPackedCompare row word 190979 512 false = true ∧ fastPackedPositive row word 190979 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window191491 : fastPackedCompare row word 191491 512 false = true ∧ fastPackedPositive row word 191491 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192003 : fastPackedCompare row word 192003 512 false = true ∧ fastPackedPositive row word 192003 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192515 : fastPackedCompare row word 192515 512 false = true ∧ fastPackedPositive row word 192515 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
