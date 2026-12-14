import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window41989 : fastPackedCompare row word 41989 512 false = true ∧ fastPackedPositive row word 41989 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window42501 : fastPackedCompare row word 42501 512 false = true ∧ fastPackedPositive row word 42501 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43013 : fastPackedCompare row word 43013 512 false = true ∧ fastPackedPositive row word 43013 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43525 : fastPackedCompare row word 43525 512 false = true ∧ fastPackedPositive row word 43525 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
