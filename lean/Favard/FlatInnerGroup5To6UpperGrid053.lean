import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window102402 : fastPackedCompare row word 102402 512 true = true ∧ fastPackedPositive row word 102402 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102914 : fastPackedCompare row word 102914 512 true = true ∧ fastPackedPositive row word 102914 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103426 : fastPackedCompare row word 103426 512 true = true ∧ fastPackedPositive row word 103426 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103938 : fastPackedCompare row word 103938 512 true = true ∧ fastPackedPositive row word 103938 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
