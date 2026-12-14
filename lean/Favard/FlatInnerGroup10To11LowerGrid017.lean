import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window32770 : fastPackedCompare row word 32770 1 false = true ∧ fastPackedPositive row word 32770 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32771 : fastPackedCompare row word 32771 512 false = true ∧ fastPackedPositive row word 32771 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33283 : fastPackedCompare row word 33283 512 false = true ∧ fastPackedPositive row word 33283 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33795 : fastPackedCompare row word 33795 512 false = true ∧ fastPackedPositive row word 33795 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
