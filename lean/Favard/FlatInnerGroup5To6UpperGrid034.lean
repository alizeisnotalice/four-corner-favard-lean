import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window65538 : fastPackedCompare row word 65538 1 true = true ∧ fastPackedPositive row word 65538 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65539 : fastPackedCompare row word 65539 512 true = true ∧ fastPackedPositive row word 65539 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66051 : fastPackedCompare row word 66051 512 true = true ∧ fastPackedPositive row word 66051 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66563 : fastPackedCompare row word 66563 512 true = true ∧ fastPackedPositive row word 66563 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
