import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window129540 : fastPackedCompare row word 129540 512 false = true ∧ fastPackedPositive row word 129540 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130052 : fastPackedCompare row word 130052 512 false = true ∧ fastPackedPositive row word 130052 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130564 : fastPackedCompare row word 130564 508 false = true ∧ fastPackedPositive row word 130564 508 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131072 : fastPackedCompare row word 131072 512 false = true ∧ fastPackedPositive row word 131072 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
