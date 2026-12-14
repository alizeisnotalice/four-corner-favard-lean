import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window100355 : fastPackedCompare row word 100355 512 false = true ∧ fastPackedPositive row word 100355 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100867 : fastPackedCompare row word 100867 512 false = true ∧ fastPackedPositive row word 100867 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101379 : fastPackedCompare row word 101379 512 false = true ∧ fastPackedPositive row word 101379 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101891 : fastPackedCompare row word 101891 512 false = true ∧ fastPackedPositive row word 101891 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
