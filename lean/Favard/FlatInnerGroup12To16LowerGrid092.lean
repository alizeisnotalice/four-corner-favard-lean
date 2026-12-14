import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window179204 : fastPackedCompare row word 179204 512 false = true ∧ fastPackedPositive row word 179204 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179716 : fastPackedCompare row word 179716 512 false = true ∧ fastPackedPositive row word 179716 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180228 : fastPackedCompare row word 180228 512 false = true ∧ fastPackedPositive row word 180228 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180740 : fastPackedCompare row word 180740 512 false = true ∧ fastPackedPositive row word 180740 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
