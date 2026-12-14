import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window50180 : fastPackedCompare row word 50180 512 false = true ∧ fastPackedPositive row word 50180 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50692 : fastPackedCompare row word 50692 512 false = true ∧ fastPackedPositive row word 50692 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51204 : fastPackedCompare row word 51204 512 false = true ∧ fastPackedPositive row word 51204 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51716 : fastPackedCompare row word 51716 512 false = true ∧ fastPackedPositive row word 51716 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
