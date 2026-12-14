import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window50691 : fastPackedCompare row word 50691 512 false = true ∧ fastPackedPositive row word 50691 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51203 : fastPackedCompare row word 51203 512 false = true ∧ fastPackedPositive row word 51203 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51715 : fastPackedCompare row word 51715 512 false = true ∧ fastPackedPositive row word 51715 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52227 : fastPackedCompare row word 52227 512 false = true ∧ fastPackedPositive row word 52227 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
