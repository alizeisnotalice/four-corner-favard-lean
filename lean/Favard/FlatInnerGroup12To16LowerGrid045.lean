import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window86024 : fastPackedCompare row word 86024 512 false = true ∧ fastPackedPositive row word 86024 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86536 : fastPackedCompare row word 86536 512 false = true ∧ fastPackedPositive row word 86536 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87048 : fastPackedCompare row word 87048 512 false = true ∧ fastPackedPositive row word 87048 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87560 : fastPackedCompare row word 87560 512 false = true ∧ fastPackedPositive row word 87560 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
