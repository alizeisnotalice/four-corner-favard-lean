import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window41988 : fastPackedCompare row word 41988 512 false = true ∧ fastPackedPositive row word 41988 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window42500 : fastPackedCompare row word 42500 512 false = true ∧ fastPackedPositive row word 42500 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43012 : fastPackedCompare row word 43012 512 false = true ∧ fastPackedPositive row word 43012 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43524 : fastPackedCompare row word 43524 512 false = true ∧ fastPackedPositive row word 43524 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
