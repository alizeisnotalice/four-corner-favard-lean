import Favard.FlatOuter54Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter54Upper
open FlatLanes

theorem window60430 : fastPackedCompare row word 60430 1024 true = true ∧ fastPackedPositive row word 60430 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61454 : fastPackedCompare row word 61454 1024 true = true ∧ fastPackedPositive row word 61454 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62478 : fastPackedCompare row word 62478 1024 true = true ∧ fastPackedPositive row word 62478 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63502 : fastPackedCompare row word 63502 1024 true = true ∧ fastPackedPositive row word 63502 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64526 : fastPackedCompare row word 64526 982 true = true ∧ fastPackedPositive row word 64526 982 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65508 : fastPackedCompare row word 65508 1 true = true ∧ fastPackedPositive row word 65508 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65509 : fastPackedCompare row word 65509 27 true = true ∧ fastPackedPositive row word 65509 27 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 27 true = true ∧ fastPackedPositive row word 65536 27 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter54Upper
